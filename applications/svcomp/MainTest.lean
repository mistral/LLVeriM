/-! Root of `svcomp_test`, the driver of `lake test`: runs `scripts/check_verdicts.py` against
the recorded `sv-benchmarks` verdicts (`AGENTS.md`, "Test driver"). -/

def main (args : List String) : IO UInt32 := do
  let pkg := ((← IO.appPath).parent >>= (·.parent) >>= (·.parent) >>= (·.parent)).getD "."
  let py ← IO.Process.spawn { cmd := "python3", args := #["-I",
    (pkg / "scripts" / "check_verdicts.py").toString] ++ args.toArray }
  py.wait
