import Pbt.Exec

/-!
# Programs that allocate, for the interpreter caps (`SemCfg.heapLimit`, `SemCfg.bulkLimit`)

`Interp.lean` says of the caps: "a heap-cap failure is the reference run at an oracle whose
`allocSucceeds` answer is `1`; a bulk cap only adds `unsupported`", and that this is "argued,
not proved". The `caps` property tests it: the capped run at the zero oracle must be

* `unsupported` because of the bulk cap, or
* exactly the result of an *uncapped* reference run (`SemCfg := {}`) at an oracle that answers
  `1` (failure) at some of the allocation-success choices and `0` elsewhere.

The oracle is not computed from the cap. The natural witness answers `1` exactly at the
allocations that returned null in the capped run (observed with `Exec.run`'s observer: the
internal-oracle counter when a call to `malloc`, `calloc` or `realloc` starts, the first internal
choice of the built-in being `allocSucceeds`, and the frame result that follows). If the reference
run at that oracle differs, a bounded depth-first search over the allocation positions of the
reference runs themselves looks for another witness before the case fails.

A generated program `main` performs a list of actions on heap slots: `malloc`, `calloc`,
`realloc`, `free`, `llvm.memset`, `llvm.memcpy`/`llvm.memmove` between slots, and `printf` with a
field width (the three kinds of step the bulk cap covers). An allocation that returns null sets a failure bit and the
program continues; every later use of a slot first checks it for null (and `realloc`'s failure
keeps the old block). At the end it sums the first byte of every live slot. The result
(failure bits plus 65536 × the byte sum) depends on which allocations failed and on the bytes the
built-ins copied and set, and runs are compared on their standard output too.
-/

namespace Pbt.Caps

open LLVM2Lean FVM LLVM2Lean.IR Plausible Pbt.Exec

inductive Act where
  | malloc (size : Nat)
  | calloc (k n : Nat)
  /-- Reallocate slot `slot` (modulo the live slots) to `size` bytes. -/
  | realloc (slot size : Nat)
  | free (slot : Nat)
  /-- Set the first `len` bytes (modulo the slot's size + 1) of slot `slot` to `v`. -/
  | memset (slot len v : Nat)
  /-- `llvm.memmove` (`move`) or `llvm.memcpy` of `len` bytes (modulo the smaller size + 1) from
  slot `src` to slot `dst`; a `memcpy` within one slot is skipped (overlap is UB). -/
  | copy (move : Bool) (dst src len : Nat)
  /-- `printf("%<width>d\n", v)`: the bulk cap also covers a field width. -/
  | print (width v : Nat)
  deriving Repr, BEq, Inhabited

structure Case where
  acts : List Act
  heapLimit : Option Nat
  bulkLimit : Option Nat
  deriving Repr, BEq, Inhabited

def sizes : List Nat := [0, 1, 2, 4, 8, 16, 24, 64, 100, 256, 1000, 4096]

def genAct : Gen Act :=
  weighted (pure (.malloc 1)) [
    (5, return .malloc (← pickD 8 sizes)),
    (2, return .calloc (← pick 0 [1, 2, 3, 10, 100]) (← pickD 8 sizes)),
    (2, return .realloc (← natIn 0 7) (← pickD 8 (sizes.drop 1))),
    (2, return .free (← natIn 0 7)),
    (2, return .memset (← natIn 0 7) (← pick 0 [1, 2, 8, 64, 4096]) (← natIn 0 255)),
    (2, return .copy (← chance 50) (← natIn 0 7) (← natIn 0 7) (← pick 0 [1, 2, 8, 64, 4096])),
    (1, return .print (← pick 0 [1, 5, 8, 20, 64, 100, 600]) (← natIn 0 1000))]

/-- The bytes the actions may allocate. -/
def Case.total (acts : List Act) : Nat :=
  acts.foldl (init := 0) fun n a => match a with
    | .malloc s => n + s
    | .calloc k m => n + k * m
    | .realloc _ s => n + s
    | _ => n

instance : Arbitrary Case where
  arbitrary := do
    let size ← Gen.getSize
    let n ← natIn 1 (2 + size)
    let acts ← (List.range n).mapM fun _ => genAct
    let total := Case.total acts
    let heapLimit ← weighted (pure none) [
      (1, pure none), (6, some <$> natIn 0 total), (1, some <$> pick 0 [1, 16])]
    let bulkLimit ← weighted (pure none) [
      (3, pure none), (2, some <$> pick 0 [1, 8, 64, 512]), (1, some <$> natIn 0 total)]
    return { acts, heapLimit, bulkLimit }

instance : Shrinkable Case where
  shrink c :=
    (List.range c.acts.length).map (fun i => { c with acts := c.acts.eraseIdx i }) ++
    (match c.bulkLimit with | some _ => [{ c with bulkLimit := none }] | none => [])

/-! ## Rendering -/

/-- The `.ll` text of `main`. -/
def Case.render (c : Case) : String := Id.run do
  let mut globals : Array String := #[
    "declare ptr @malloc(i64)", "declare ptr @calloc(i64, i64)", "declare ptr @realloc(ptr, i64)",
    "declare void @free(ptr)", "declare void @llvm.memset.p0.i64(ptr, i8, i64, i1)",
    "declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)",
    "declare void @llvm.memmove.p0.p0.i64(ptr, ptr, i64, i1)", "declare i32 @printf(ptr, ...)"]
  let mut out : Array String := #[
    "", "define i32 @main() {", "entry:", "  %acc = alloca i32", "  store i32 0, ptr %acc",
    "  %sum = alloca i32", "  store i32 0, ptr %sum"]
  -- Live slots: the pointer (null if its allocation failed) and the bytes it surely has.
  let mut slots : Array (String × Nat) := #[]
  let mut cur := "entry"
  let failBit (k : Nat) : Array String := #[
    s!"  %o{k} = load i32, ptr %acc", s!"  %n{k} = or i32 %o{k}, {2 ^ (k % 16)}",
    s!"  store i32 %n{k}, ptr %acc"]
  -- `alloc k call size`: call, then set the failure bit or tag the first byte.
  let alloc (k : Nat) (call : String) (size : Nat) : Array String :=
    #[s!"  %p{k} = {call}", s!"  %c{k} = icmp eq ptr %p{k}, null",
      s!"  br i1 %c{k}, label %f{k}, label %s{k}", s!"f{k}:"] ++ failBit k ++
    #[s!"  br label %j{k}", s!"s{k}:"] ++
    (if size ≥ 1 then #[s!"  store i8 {k + 1}, ptr %p{k}"] else #[]) ++
    #[s!"  br label %j{k}", s!"j{k}:"]
  let mut k := 0
  for a in c.acts do
    match a with
    | .malloc s =>
      out := out ++ alloc k s!"call ptr @malloc(i64 {s})" s
      slots := slots.push (s!"%p{k}", s)
      cur := s!"j{k}"
    | .calloc n m =>
      out := out ++ alloc k s!"call ptr @calloc(i64 {n}, i64 {m})" (n * m)
      slots := slots.push (s!"%p{k}", n * m)
      cur := s!"j{k}"
    | .realloc i s =>
      if slots.isEmpty then continue
      let (p, sz) := slots[i % slots.size]!
      out := out ++ #[
        s!"  %c{k} = icmp eq ptr {p}, null", s!"  br i1 %c{k}, label %j{k}, label %d{k}",
        s!"d{k}:", s!"  %q{k} = call ptr @realloc(ptr {p}, i64 {s})",
        s!"  %e{k} = icmp eq ptr %q{k}, null", s!"  br i1 %e{k}, label %f{k}, label %s{k}",
        s!"f{k}:"] ++ failBit k ++ #[s!"  br label %j{k}", s!"s{k}:", s!"  br label %j{k}",
        s!"j{k}:",
        s!"  %p{k} = phi ptr [ {p}, %{cur} ], [ {p}, %f{k} ], [ %q{k}, %s{k} ]"]
      slots := slots.set! (i % slots.size) (s!"%p{k}", min sz s)
      cur := s!"j{k}"
    | .free i =>
      if slots.isEmpty then continue
      let (p, _) := slots[i % slots.size]!
      out := out.push s!"  call void @free(ptr {p})"
      slots := slots.eraseIdx! (i % slots.size)
    | .memset i len v =>
      if slots.isEmpty then continue
      let (p, sz) := slots[i % slots.size]!
      out := out ++ #[
        s!"  %c{k} = icmp eq ptr {p}, null", s!"  br i1 %c{k}, label %j{k}, label %d{k}",
        s!"d{k}:", s!"  call void @llvm.memset.p0.i64(ptr {p}, i8 {v % 256}, i64 {len % (sz + 1)}, i1 false)",
        s!"  br label %j{k}", s!"j{k}:"]
      cur := s!"j{k}"
    | .copy move d src len =>
      if slots.isEmpty then continue
      let (dp, dsz) := slots[d % slots.size]!
      let (sp, ssz) := slots[src % slots.size]!
      if !move && d % slots.size == src % slots.size then continue
      let f := if move then "memmove" else "memcpy"
      out := out ++ #[
        s!"  %a{k} = icmp eq ptr {dp}, null", s!"  %b{k} = icmp eq ptr {sp}, null",
        s!"  %c{k} = or i1 %a{k}, %b{k}", s!"  br i1 %c{k}, label %j{k}, label %d{k}",
        s!"d{k}:", s!"  call void @llvm.{f}.p0.p0.i64(ptr {dp}, ptr {sp}, i64 {len % (min dsz ssz + 1)}, i1 false)",
        s!"  br label %j{k}", s!"j{k}:"]
      cur := s!"j{k}"
    | .print w v =>
      let fmt := s!"%{w}d"
      globals := globals.push s!"@fmt{k} = private constant [{fmt.length + 2} x i8] c\"{fmt}\\0A\\00\""
      out := out.push s!"  %w{k} = call i32 (ptr, ...) @printf(ptr @fmt{k}, i32 {v})"
    k := k + 1
  -- Sum the first byte of every slot that has one.
  for (p, sz) in slots, i in [0:slots.size] do
    if sz == 0 then continue
    out := out ++ #[
      s!"  %ce{i} = icmp eq ptr {p}, null", s!"  br i1 %ce{i}, label %je{i}, label %de{i}",
      s!"de{i}:", s!"  %l{i} = load i8, ptr {p}", s!"  %z{i} = zext i8 %l{i} to i32",
      s!"  %t{i} = load i32, ptr %sum", s!"  %u{i} = add i32 %t{i}, %z{i}",
      s!"  store i32 %u{i}, ptr %sum", s!"  br label %je{i}", s!"je{i}:"]
  out := out ++ #[
    "  %fails = load i32, ptr %acc", "  %bytes = load i32, ptr %sum",
    "  %hi = shl i32 %bytes, 16", "  %r = add i32 %fails, %hi", "  ret i32 %r", "}", ""]
  return "\n".intercalate (globals ++ out).toList

instance : Repr Case where
  reprPrec c _ := s!"heapLimit {c.heapLimit}, bulkLimit {c.bulkLimit}, actions {repr c.acts}\n" ++
    c.render

/-! ## The property -/

def fuel : Nat := 100000

/-- The internal-oracle positions at which a `malloc`, `calloc` or `realloc` call starts. -/
def allocTap (m : Module) (acc : Array Nat) (x : MCfg) (_ : List Event) : Array Nat :=
  match x.1 with
  | .call c _ => match c.code with
    | .decl d =>
      if (m.decls[d]?.map (·.name)).any (["malloc", "calloc", "realloc"].contains ·) then
        acc.push x.2.ticks.int
      else acc
    | _ => acc
  | _ => acc

/-- The uncapped reference run of `main` at the oracle that answers `1` at the positions `S`
(allocation failures) and `0` elsewhere, with the allocation positions it reached. -/
def refRun (m : Module) (S : List Nat) : (RunRes × List UInt8) × Array Nat :=
  let o : Orc := ⟨fun k => if S.contains k then 1 else 0, fun _ => 0⟩
  runOut {} m 0 [] o fuel (allocTap m) #[]

/-- Search a set of allocation failures under which the reference run gives `target`; `d` bounds
the depth (the number of allocations), the state counts the runs, at most `maxRuns`. -/
def search (m : Module) (target : RunRes × List UInt8) (maxRuns : Nat := 256) :
    Nat → List Nat → StateM Nat (Option (List Nat))
  | 0, _ => pure none
  | d + 1, S => do
    if (← get) ≥ maxRuns then return none
    modify (· + 1)
    let (r, pos) := refRun m S
    if r == target then return some S
    for p in pos do
      if S.all (· < p) then
        if let some S' ← search m target maxRuns d (S ++ [p]) then return some S'
    return none

/-- The observer of the capped run: the positions of the allocation calls that returned null.
`pending` is the position of the allocation call in progress (its built-in runs in one step, so
the next frame result is its own). -/
def nullTap (m : Module) (st : Option Nat × Array Nat) (x : MCfg) (_ : List Event) :
    Option Nat × Array Nat :=
  let (pending, nulls) := st
  match x.1, pending with
  | .ret (.ret v) _, some p => (none, if v == .ptr (.val Ptr.null) then nulls.push p else nulls)
  | .call c _, _ => match c.code with
    | .decl d =>
      if (m.decls[d]?.map (·.name)).any (["malloc", "calloc", "realloc"].contains ·) then
        (some x.2.ticks.int, nulls)
      else st
    | _ => st
  | _, _ => st

/-- Whether a message is the bulk cap's. -/
def isBulk (msg : String) : Bool := (msg.splitOn "too large for the interpreter").length > 1

/-- The property, with a label: how the capped run relates to the reference runs. -/
def law (c : Case) (depth : Option Nat := none) : Option String × String :=
  match (LLVM2Lean.Frontend.parseModule c.render).mapError ("parse: " ++ ·) >>= fun raw =>
      elabCheck raw with
  | .error e => (some s!"front end rejects the generated program: {e}", "rejected")
  | .ok m =>
    let ((capped, out), (_, nulls)) := runOut { heapLimit := c.heapLimit, bulkLimit := c.bulkLimit }
      m 0 [] Orc.zero fuel (nullTap m) (none, #[])
    match capped with
    | .out (.unsupported msg) =>
      if isBulk msg && c.bulkLimit.isSome then
        (none, s!"unsupported (bulk cap: {(msg.splitOn " ").head!.replace ":" ""})")
      else (some s!"capped run unsupported for another reason: {msg}", "unsupported")
    | .timeout | .stuck | .out (.illFormed _) =>
      (some s!"capped run ended badly: {repr capped}", "bad")
    | _ =>
      -- The natural witness: fail exactly the allocations that returned null under the cap
      -- (at the zero oracle, every allocation succeeds without a cap).
      let witness := if depth.isSome then [] else nulls.toList
      if (refRun m witness).1 == (capped, out) then
        (none, if witness.isEmpty then "same as uncapped" else s!"heap cap failed {witness.length} allocation(s)")
      else
      let nAlloc := depth.getD (c.acts.length + 1)
      match (search m (capped, out) 256 nAlloc []).run' 0 with
      | some S => (none, s!"found by search ({S.length} failures)")
      | none =>
        (some s!"capped run {repr capped} is no reference run at any allocation-failure oracle; \
          uncapped run at the zero oracle: {repr (refRun m []).1.1}", "no matching oracle")

end Pbt.Caps
