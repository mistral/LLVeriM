import FVM.Libraries.TestKit
import FVM.Tests.TestKit.GuardCase

/-! FVM's test runner `fvm-cases`: the `#guard_case`s of the imports, compiled (lakefile.toml). -/

#check_light_init FVM

/-- The runner: the cases of the imports, selected by the arguments (`FVM.TestKit.driver`). -/
def main (args : List String) : IO UInt32 := FVM.TestKit.driver guard_cases% args
