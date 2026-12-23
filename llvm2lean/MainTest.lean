/-! Root of `llvm2lean_test`, the driver of `lake test`: `sh scripts/check.sh --only difftest,neg`
(the recorded checks that `lake build` does not run), found from `.lake/build/bin/`. -/

def main (args : List String) : IO UInt32 := do
  let pkg := ((← IO.appPath).parent >>= (·.parent) >>= (·.parent) >>= (·.parent)).getD "."
  let sh ← IO.Process.spawn { cmd := "sh", args := #[(pkg / "scripts" / "check.sh").toString,
    "--only", "difftest,neg"] ++ args.toArray }
  sh.wait
