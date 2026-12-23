import Pbt

/-!
# `pbt`: the property-based test driver (`lake test`)

`pbt [--n N] [--size S] [--seed K] [--from I] [--only NAME,…] [--list] [--canary] [--dump DIR K]`

Runs every property (or those named) with `N` cases each (default: the property's own count),
sizes `0 … S` (default `10`), seed `K` (default `0`). Exit code 1 if a property fails.
`--canary` runs the canaries instead (deliberately wrong laws that must fail; exit code 1 if one
passes). `--dump-printf DIR K` writes a C program printing `K` `printf` cases and the semantics' output for
them (compare with a native C library). `--dump DIR K` writes `K` generated programs (`gen-i.ll`) and allocating programs (`caps-i.ll`)
to `DIR`, for checking the generators with `llvm-as`.
-/

open Pbt

structure Opts where
  n : Option Nat := none
  size : Nat := 10
  seed : Nat := 0
  start : Nat := 0
  only : List String := []
  list : Bool := false
  dump : Option (String × Nat) := none
  canary : Bool := false
  dumpPrintf : Option (String × Nat) := none

partial def parseOpts (o : Opts) : List String → Except String Opts
  | [] => .ok o
  | "--n" :: v :: r => do parseOpts { o with n := some (← num v) } r
  | "--size" :: v :: r => do parseOpts { o with size := ← num v } r
  | "--seed" :: v :: r => do parseOpts { o with seed := ← num v } r
  | "--from" :: v :: r => do parseOpts { o with start := ← num v } r
  | "--only" :: v :: r => parseOpts { o with only := v.splitOn "," } r
  | "--list" :: r => parseOpts { o with list := true } r
  | "--canary" :: r => parseOpts { o with canary := true } r
  | "--dump-printf" :: d :: k :: r => do parseOpts { o with dumpPrintf := some (d, ← num k) } r
  | "--dump" :: d :: k :: r => do parseOpts { o with dump := some (d, ← num k) } r
  | a :: _ => .error s!"unknown argument {a}"
where
  num (s : String) : Except String Nat := match s.toNat? with
    | some n => .ok n
    | none => .error s!"not a number: {s}"

def dump (dir : String) (k size seed : Nat) : IO Unit := do
  IO.FS.createDirAll dir
  for i in [0:k] do
    match sample (Prog.genCase size) size (seed * 1000003 + i) with
    | .ok c =>
      IO.FS.writeFile s!"{dir}/gen-{i}.ll" c.text
      IO.FS.writeFile s!"{dir}/impl-{i}.ll" c.implicitText
    | .error e => IO.eprintln e
    match sample (Plausible.Arbitrary.arbitrary : Plausible.Gen Caps.Case) size (seed * 1000003 + i) with
    | .ok c => IO.FS.writeFile s!"{dir}/caps-{i}.ll" c.render
    | .error e => IO.eprintln e

def main (args : List String) : IO UInt32 := do
  let o ← match parseOpts {} args with
    | .ok o => pure o
    | .error e => IO.eprintln e; return 2
  if o.list then
    for p in all ++ canaries do IO.println s!"{p.name} ({p.cases} cases): {p.doc}"
    return 0
  if o.canary then
    -- Every canary must fail; report how soon.
    let mut missed := 0
    for p in canaries.filter (o.only.isEmpty || o.only.contains ·.name) do
      let r ← p.run (o.n.getD p.cases) o.size o.seed o.start
      match r.failure with
      | some f =>
        IO.println s!"CAUGHT {r.name}: at case {f.index} ({r.cases} cases, {r.ms} ms), shrunk in {f.shrinks} steps"
        IO.println s!"  {f.message}\n{f.input}"
      | none =>
        missed := missed + 1
        IO.println s!"MISSED {r.name}: {r.cases} cases in {r.ms} ms"
    return if missed == 0 then 0 else 1
  if let some (dir, k) := o.dumpPrintf then
    -- A C program printing `k` cases, and the bytes the semantics prints for them.
    IO.FS.createDirAll dir
    let mut calls := #[]
    let mut want := #[]
    for i in [0:k] do
      if let .ok c := sample (Plausible.Arbitrary.arbitrary : Plausible.Gen Printf.Case) o.size
          (o.seed * 1000003 + i) then
        if let some (call, out) := c.cCall then
          calls := calls.push call
          want := want.push (out ++ "\n@@\n")
    IO.FS.writeFile s!"{dir}/printf.c"
      ("#include <stdio.h>\nint main(void) {\n" ++ "\n".intercalate calls.toList ++ "\n  return 0;\n}\n")
    -- Output characters are bytes (Latin-1).
    IO.FS.writeBinFile s!"{dir}/expected.txt"
      ⟨(String.join want.toList).toList.toArray.map fun ch => ch.toNat.toUInt8⟩
    IO.println s!"{calls.size} printing cases written to {dir}"
    return 0
  if let some (dir, k) := o.dump then
    dump dir k o.size o.seed
    return 0
  let props := if o.only.isEmpty then all else all.filter (o.only.contains ·.name)
  let mut failed := 0
  let mut total := 0
  for p in props do
    let r ← p.run (o.n.getD p.cases) o.size o.seed o.start
    total := total + r.ms
    let hist := ", ".intercalate (r.labels.map fun (l, k) => s!"{l}: {k}")
    match r.failure with
    | none => IO.println s!"PASS {r.name}: {r.cases} cases in {r.ms} ms [{hist}]"
    | some f =>
      failed := failed + 1
      IO.println s!"FAIL {r.name}: case {f.index} (seed {o.seed}) after {r.cases} cases in {r.ms} ms"
      IO.println s!"  {f.message}"
      IO.println s!"  shrunk input ({f.shrinks} steps):\n{f.input}"
    (← IO.getStdout).flush
  IO.println s!"{props.length - failed}/{props.length} properties passed in {total} ms"
  return if failed == 0 then 0 else 1
