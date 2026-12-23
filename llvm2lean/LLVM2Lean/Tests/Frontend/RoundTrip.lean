import LLVM2Lean.Frontend

/-!
# Round-trip driver

`Tests.Frontend.RoundTrip.main [IN.ll, OUT.ll]` parses `IN.ll` and writes the printed module to
`OUT.ll` (or stdout when `OUT.ll` is `-`). Exit code 1 on a parse error, with the message on
stderr. The `ll-roundtrip` executable runs it (`lake exe ll-roundtrip IN.ll OUT.ll`, root
`MainRoundTrip.lean`), and `LLVM2Lean/Tests/Frontend/roundtrip.sh` drives it over a corpus.

With `--time`, also reports the parse and print time. The input is read as bytes, so string
constants may hold bytes that are not UTF-8, as LLVM allows.
-/

open LLVM2Lean.Frontend

def Tests.Frontend.RoundTrip.main (args : List String) : IO UInt32 := do
  let (timed, args) := (args.contains "--time", args.filter (· != "--time"))
  let [inp, out] := args
    | IO.eprintln "usage: RoundTrip [--time] IN.ll OUT.ll|-"; return 2
  -- Read bytes: a `.ll` file may hold any byte inside a string constant.
  let src ← IO.FS.readBinFile inp
  let t0 ← IO.monoMsNow
  match parseModuleBytes src with
  | .error e => IO.eprintln s!"{inp}: {e}"; return 1
  | .ok m =>
    let t1 ← IO.monoMsNow
    let txt := print m
    let t2 ← IO.monoMsNow
    if out == "-" then IO.print txt else IO.FS.writeFile out txt
    if timed then
      IO.eprintln s!"{inp}: parse {t1 - t0} ms, print {t2 - t1} ms ({txt.length} chars)"
    return 0
