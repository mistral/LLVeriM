import Interp

/-!
# Tests of `llvm2lean-run`'s oracle modes (`Interp.lean`)

* **The zero oracle is unchanged**: on small programs covering every verdict, the seven fields of
  the README schema are exactly what the executable printed before the seeded modes were added
  (strings taken from that executable's output).
* **Choice counts**: `internal_choices` is `0` for programs without value choices, whatever their
  allocations and placements; one per `freeze`d scalar leaf.
* **Seeds**: a seeded run is the run at a fixed oracle, by definition; `freeze poison` and a frozen
  uninitialised load give different values under different seeds; allocations of the built-ins
  still succeed under every seed, the seeds' answers reaching the environment steps.
* **Fail seeds** (`--fail-seed`): some seed makes `malloc` return null; rate `1` fails every
  allocation; seed `0`'s answers are sparse.
* **Layout seeds** (`--layout-seed`): two allocas compare in each of the three ways LangRef allows
  (`ptr_cmp_objects`), where every other mode keeps the bump-pointer layout.
* **Threads**: a seed makes a condition wait wake spuriously; `--oracle-list` is the main thread's,
  and a `1` at `pthread_create`'s choice reaches the `noundef` UB of a join of the unwritten id;
  a module that declares a thread-library function but never spawns runs each seed as a module
  without threads does; `--env-seed` is `unsupported` there.
* **`--outcomes`**: distinct outcomes with their modes, `outcomes_complete: false`, no seeds after
  a `det` run that exhausted its fuel.
* **Replays** (`--oracle-list`, `--env-list`, mode `list`): zero answers give `det`'s outcome; a
  seed's internal answers give that seed's run again, on every program and path; the environment
  answers of `--env-seed` give its run again; an environment that answers `3` everywhere aborts an
  external call.
* **Declared globals**: a declaration's contents are the mode's first environment answers, read
  before the start state's.
* The command line.
-/

namespace LLVM2Lean.Tests.InterpCli.Oracle

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Interp

/-- Run `src` as file `t.ll`, with fuel `fuel`. -/
def run (src : String) (mode : Mode := .det) (fuel : Nat := 10000) : Record :=
  runFile fuel "t.ll" src.toUTF8 mode

/-- The seven fields of the README schema, rendered as before the seeded modes. -/
def old7 (r : Record) : String :=
  (JVal.obj ([("file", .str r.file), ("mode", .str r.mode)] ++ r.outcome ++
    [("detail", optStr r.detail)])).render

/-- The value of a record, rendered. -/
def val (r : Record) : String := r.value.render

/-- The choice counts `(internal, alloc, layout)`. -/
def counts (r : Record) : Option (Nat × Nat × Nat) :=
  r.choices.map fun c => (c.value, c.alloc, c.layout)

/-- A record's outcome, its mode and choice counts aside. -/
def outc' (r : Record) : String := (JVal.obj r.outcome).render

/-! ## Programs -/

def retSrc := "define i32 @main() {\n  ret i32 300\n}\n"

def printfSrc := "
@fmt = private constant [4 x i8] c\"%d\\0A\\00\"
declare i32 @printf(ptr, ...)
define i32 @main() {
  %r = call i32 (ptr, ...) @printf(ptr @fmt, i32 7)
  ret i32 0
}
"

def divzeroSrc := "define i32 @main() {\n  %x = sdiv i32 1, 0\n  ret i32 %x\n}\n"

def poisonSrc := "define i32 @main() {\n  %x = add nsw i32 2147483647, 1\n  ret i32 %x\n}\n"

def exitSrc := "declare void @exit(i32)\ndefine i32 @main() {\n  call void @exit(i32 259)\n  unreachable\n}\n"

def abortSrc := "declare void @abort()\ndefine i32 @main() {\n  call void @abort()\n  unreachable\n}\n"

def spinSrc := "define i32 @main() {\nentry:\n  br label %h\nh:\n  br label %h\n}\n"

def heapSrc := "
declare ptr @malloc(i64)
define i32 @main() {
  %p = call ptr @malloc(i64 4)
  store i32 5, ptr %p
  %v = load i32, ptr %p
  ret i32 %v
}
"

def newSrc := "
declare ptr @_Znwm(i64)
define i32 @main() {
  %p = call ptr @_Znwm(i64 4)
  store i32 9, ptr %p
  %v = load i32, ptr %p
  ret i32 %v
}
"

def argvSrc := "
define i32 @main(i32 %argc, ptr %argv) {
  %s = load ptr, ptr %argv
  %c = load i8, ptr %s
  %r = zext i8 %c to i32
  ret i32 %r
}
"

/-- A volatile store of a width the semantics does not run; the module states x86-64's layout, which
`i128` reads (without one the front end rejects it, `Elab.checkDefaultLayout`). -/
def volatileSrc := "target datalayout = \"e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128\"\ndefine i32 @main() {\n  %p = alloca i128\n  store volatile i128 1, ptr %p\n  ret i32 0\n}\n"

def freezeSrc := "define i32 @main() {\n  %f = freeze i32 poison\n  ret i32 %f\n}\n"

/-- An uninitialised load is poison; frozen, it is the seed's choice. -/
def uninitSrc := "
define i32 @main() {
  %p = alloca i32
  %v = load i32, ptr %p
  %f = freeze i32 %v
  ret i32 %f
}
"

def vecSrc := "
define i32 @main() {
  %f = freeze <2 x i32> poison
  %a = extractelement <2 x i32> %f, i32 0
  ret i32 %a
}
"

/-- A frozen bit decides whether `malloc` is called at all: `0` on the false edge, `1` after a
successful `malloc`, `2` if it returned null. -/
def branchySrc := "
declare ptr @malloc(i64)
define i32 @main() {
  %f = freeze i1 poison
  br i1 %f, label %m, label %n
m:
  %p = call ptr @malloc(i64 4)
  %z = icmp eq ptr %p, null
  %r = select i1 %z, i32 2, i32 1
  ret i32 %r
n:
  ret i32 0
}
"

/-! ## The zero oracle is unchanged -/

#guard old7 (run retSrc) == "{\"file\": \"t.ll\", \"mode\": \"det\", \"verdict\": \"ret\", \"value\": 44, \"stdout\": \"\", \"ub_message\": null, \"detail\": null}"
#guard old7 (run printfSrc) == "{\"file\": \"t.ll\", \"mode\": \"det\", \"verdict\": \"ret\", \"value\": 0, \"stdout\": \"7\\n\", \"ub_message\": null, \"detail\": null}"
#guard old7 (run divzeroSrc) == "{\"file\": \"t.ll\", \"mode\": \"det\", \"verdict\": \"ub\", \"value\": null, \"stdout\": \"\", \"ub_message\": \"sdiv: divisor may be zero, or INT_MIN / -1\", \"detail\": null}"
#guard old7 (run poisonSrc) == "{\"file\": \"t.ll\", \"mode\": \"det\", \"verdict\": \"ret\", \"value\": \"poison\", \"stdout\": \"\", \"ub_message\": null, \"detail\": null}"
#guard old7 (run exitSrc) == "{\"file\": \"t.ll\", \"mode\": \"det\", \"verdict\": \"ret\", \"value\": 3, \"stdout\": \"\", \"ub_message\": null, \"detail\": null}"
#guard old7 (run abortSrc) == "{\"file\": \"t.ll\", \"mode\": \"det\", \"verdict\": \"ret\", \"value\": \"abort\", \"stdout\": \"\", \"ub_message\": null, \"detail\": null}"
#guard old7 (run spinSrc (fuel := 1000)) == "{\"file\": \"t.ll\", \"mode\": \"det\", \"verdict\": \"timeout\", \"value\": null, \"stdout\": \"\", \"ub_message\": null, \"detail\": \"fuel (1000 steps) exhausted\"}"
#guard old7 (run heapSrc) == "{\"file\": \"t.ll\", \"mode\": \"det\", \"verdict\": \"ret\", \"value\": 5, \"stdout\": \"\", \"ub_message\": null, \"detail\": null}"
#guard old7 (run newSrc) == "{\"file\": \"t.ll\", \"mode\": \"det\", \"verdict\": \"ret\", \"value\": 9, \"stdout\": \"\", \"ub_message\": null, \"detail\": null}"
-- `argv[0]` is the file name: `t`.
#guard old7 (run argvSrc) == "{\"file\": \"t.ll\", \"mode\": \"det\", \"verdict\": \"ret\", \"value\": 116, \"stdout\": \"\", \"ub_message\": null, \"detail\": null}"
#guard old7 (run volatileSrc) == "{\"file\": \"t.ll\", \"mode\": \"det\", \"verdict\": \"unsupported\", \"value\": null, \"stdout\": \"\", \"ub_message\": null, \"detail\": \"volatile store of a type, width or alignment the semantics does not run (scalars of 1, 2, 4 or 8 natural bytes)\"}"
#guard old7 (run freezeSrc) == "{\"file\": \"t.ll\", \"mode\": \"det\", \"verdict\": \"ret\", \"value\": 0, \"stdout\": \"\", \"ub_message\": null, \"detail\": null}"
#guard old7 (run uninitSrc) == "{\"file\": \"t.ll\", \"mode\": \"det\", \"verdict\": \"ret\", \"value\": 0, \"stdout\": \"\", \"ub_message\": null, \"detail\": null}"
#guard old7 (run branchySrc) == "{\"file\": \"t.ll\", \"mode\": \"det\", \"verdict\": \"ret\", \"value\": 0, \"stdout\": \"\", \"ub_message\": null, \"detail\": null}"

-- The full record: the seven fields, with the output and input fields after `ub_message`, then the
-- stage and the counts.
#guard (run retSrc).render == "{\"file\": \"t.ll\", \"mode\": \"det\", \"verdict\": \"ret\", \"value\": 44, \"stdout\": \"\", \"ub_message\": null, \"stderr\": \"\", \"outputs\": {}, \"inputs_used\": {}, \"signal\": null, \"detail\": null, \"stage\": \"run\", \"internal_choices\": 0, \"alloc_choices\": 0, \"layout_choices\": 4}"

/-! ## Choice counts -/

-- No value choice: `internal_choices` is `0`. `main`, the start function of the start link and
-- their blocks are four placements; each global, declaration (a start built-in's included),
-- `alloca`, heap block and `argv` block is one more, and so is the initial thread's `errno`
-- object the link adds to a module that declares a built-in that sets `errno` (`printf`,
-- `malloc`; not `operator new`): `Start.needsErrno`.
#guard counts (run retSrc) == some (0, 0, 4)
#guard counts (run printfSrc) == some (0, 0, 7)
#guard counts (run divzeroSrc) == some (0, 0, 4)
#guard counts (run volatileSrc) == some (0, 0, 5)
#guard counts (run argvSrc) == some (0, 0, 8)
#guard counts (run spinSrc (fuel := 1000)) == some (0, 0, 5)
-- An allocation of a built-in is one allocation choice and one placement.
#guard counts (run heapSrc) == some (0, 1, 7)
#guard counts (run newSrc) == some (0, 1, 6)
-- One value choice per scalar leaf frozen.
#guard counts (run freezeSrc) == some (1, 0, 4)
#guard counts (run uninitSrc) == some (1, 0, 5)
#guard counts (run vecSrc) == some (2, 0, 4)
-- A seeded run counts its own path's choices.
#guard (List.range 8).all fun n =>
  counts (run branchySrc (.seed n)) == some (1, 0, 8) ||
    counts (run branchySrc (.seed n)) == some (1, 1, 9)

/-! ## Seeds -/

/-- The values of seeds `1..k`. -/
def seedVals (src : String) (k : Nat := 3) : List String :=
  (List.range k).map fun i => val (run src (.seed (i + 1)))

#guard (run freezeSrc (.seed 1)).mode == "oseed:1"
-- `freeze poison`, and a frozen uninitialised load, differ across seeds (and from `det`).
#guard (seedVals freezeSrc).eraseDups.length == 3
#guard !(seedVals freezeSrc).contains "0"
-- The start link's own placements read none of the mode's answers (`withStart`): `freeze` reads
-- the program's third internal answer (`main`'s code and label blocks first), as before the link,
-- and in `main(i32, ptr)` its fifth (`argv`'s two blocks next, as llubi's `argv` before the link).
#guard val (run freezeSrc (.list [0, 0, 5] [])) == "5" && val (run freezeSrc (.list [0, 5] [])) == "0"
def argvFreezeSrc := "define i32 @main(i32 %argc, ptr %argv) {\n  %f = freeze i32 poison\n  ret i32 %f\n}\n"
#guard val (run argvFreezeSrc (.list [0, 0, 0, 0, 5] [])) == "5"
#guard (seedVals uninitSrc).eraseDups.length == 3
-- Seed `0` is pseudo-random too, not `det`.
#guard val (run freezeSrc (.seed 0)) != "0"
-- Without a value choice, every seed agrees with `det`: the allocations of the built-ins succeed
-- (no null `malloc`, no `unsupported` failing `operator new`), since a pseudo-random answer is `1`
-- for one value in `2^64` only.
#guard (seedVals heapSrc 64).all (· == "5")
#guard (seedVals newSrc 64).all (· == "9")
#guard (seedVals printfSrc 4).all (· == "0") &&
  (List.range 4).all fun i => (run printfSrc (.seed i)).stdout == "7\n"
-- A seed whose frozen bit is `1` calls `malloc`, which succeeds: values `0` or `1`, never `2`.
#guard (seedVals branchySrc 8).all (· ∈ ["0", "1"]) && (seedVals branchySrc 8).contains "1"

/-! ### A seeded run is the run at a fixed oracle -/

/-- **Seed `n`'s run is the run at the fixed oracle of `seedAnswers n`**, by definition: no premise
about the path it takes. -/
example (p : Prepared) (n : Nat) :
    p.runSeed n = (p.run { Orc.zero with int := seedAnswers n } s!"oseed:{n}").record := rfl

/-- So is the record of `--oracle-seed n` for a module without threads. -/
example (n : Nat) : (Mode.seed n).orc = seedOrc n := rfl

/-- A finished seeded run is the reference run at its oracle (`Exec.run_done`, stated for every
oracle). -/
example (p : Prepared) (n : Nat) (t₀ t₁ : Tally) (out : Array Event) (y : MEnd)
    (h : Exec.run p.opts.cfg p.m p.setup (seedOrc n) Tally.tap p.opts.fuel t₀ = (.done out y, t₁)) :
    (runSetup p.opts.cfg p.m p.setup).run (seedOrc n) St.init = .ret out.toList y :=
  Exec.run_done _ _ _ _ _ _ _ _ _ _ h

/-- The main thread of a threaded module reads the sequential seed's oracle (`porcSeeded_root`),
and the other threads unrelated ones. -/
example (n : Nat) :
    (Mode.seed n).porc.map (·.thr Concurrency.Tid.root) = some ((Mode.seed n).orc) := rfl
#guard (List.range 8).all fun n =>
  threadSeed n [0] != n && threadSeed n [1] != threadSeed n [0] && threadSeed n [0, 0] != threadSeed n [0]

/-! ## Fail seeds -/

/-- `main` returns `1` when `malloc` returned null. -/
def mallocNullSrc := "
declare ptr @malloc(i64)
define i32 @main() {
  %p = call ptr @malloc(i64 4)
  %z = icmp eq ptr %p, null
  %r = zext i1 %z to i32
  ret i32 %r
}
"

#guard (run mallocNullSrc (.fail 3 failRate)).mode == "fseed:3"
#guard (run mallocNullSrc (.fail 3 4)).mode == "fseed:3:4"
-- Under `det` and every seed `malloc` succeeds; some fail seed in `1..32` makes it return null.
#guard val (run mallocNullSrc) == "0" && (seedVals mallocNullSrc 32).all (· == "0")
#guard (List.range 32).any fun n => val (run mallocNullSrc (.fail (n + 1) failRate)) == "1"
-- At rate `1` every answer is `1`: every allocation fails.
#guard val (run mallocNullSrc (.fail 0 1)) == "1" && val (run newSrc (.fail 0 1)) == "null" &&
  (run newSrc (.fail 0 1)).verdict == "unsupported"
-- The answers are `0` and `1` only, about one in `16` being `1`.
#guard (List.range 4096).all fun i => failAnswers failRate 3 i ≤ 1
#guard let k := ((List.range 4096).filter (failAnswers failRate 3 · == 1)).length; 128 < k && k < 384

/-! ## Layout seeds -/

/-- `ptr_cmp_objects` (bench card F2): `before(&a, &b) + 2 * adjacent(&a, &b)` over two allocas,
`0` when `b` lies below `a`, `1` above and apart, `3` right after `a`. -/
def ptrCmpSrc := "
define i32 @before(ptr noundef %p, ptr noundef %q) {
entry:
  %cmp = icmp ult ptr %p, %q
  %conv = zext i1 %cmp to i32
  ret i32 %conv
}
define i32 @adjacent(ptr noundef %p, ptr noundef %q) {
entry:
  %add.ptr = getelementptr inbounds i32, ptr %p, i64 1
  %cmp = icmp eq ptr %add.ptr, %q
  %conv = zext i1 %cmp to i32
  ret i32 %conv
}
define i32 @main() {
entry:
  %a = alloca i32, align 4
  %b = alloca i32, align 4
  store i32 1, ptr %a, align 4
  store i32 2, ptr %b, align 4
  %call = call i32 @before(ptr noundef %a, ptr noundef %b)
  %call1 = call i32 @adjacent(ptr noundef %a, ptr noundef %b)
  %mul = mul nsw i32 2, %call1
  %add = add nsw i32 %call, %mul
  ret i32 %add
}
"

#guard (run ptrCmpSrc (.layout 5)).mode == "lseed:5"
-- `det` and the seeds keep the bump-pointer layout: `b` right after `a`'s 16-byte slot, `1`.
#guard val (run ptrCmpSrc) == "1" && (seedVals ptrCmpSrc 16).all (· == "1")
-- Layout seeds `1..128` reach the three outcomes, and never `2`.
#guard ((List.range 128).map fun n => val (run ptrCmpSrc (.layout (n + 1)))).eraseDups.mergeSort
  (· ≤ ·) == ["0", "1", "3"]
-- An address-like answer is nonzero, a multiple of 4 and below `2^46`; about half are.
#guard (List.range 4096).all fun i =>
  let a := layoutAnswers 7 i; a == seedAnswers 7 i || (a ≠ 0 && a % 4 == 0 && a < 2 ^ 46)
#guard let k := ((List.range 4096).filter fun i => layoutAnswers 7 i != seedAnswers 7 i).length
  1792 < k && k < 2304

/-! ## Threads -/

/-- The declarations of the threaded programs. -/
def thrDecls : String := "
declare i32 @pthread_create(ptr noundef, ptr noundef, ptr noundef, ptr noundef)
declare i32 @pthread_join(i64 noundef, ptr noundef)
declare i32 @pthread_mutex_lock(ptr)
declare i32 @pthread_mutex_unlock(ptr)
declare i32 @pthread_cond_init(ptr, ptr)
declare i32 @pthread_cond_wait(ptr, ptr)
declare i32 @pthread_cond_broadcast(ptr)
"

/-- A handshake whose `main` tests its predicate once (`if`, not a loop; bench card
`condvar_bb_if`): the child sets `@done` and broadcasts under `@m`. Woken, `main` returns
`@done + 1`: `11`, or `1` after a spurious wake-up, which POSIX allows. -/
def condIfSrc : String := thrDecls ++ "
@m = global [40 x i8] zeroinitializer, align 8
@cv = global [48 x i8] zeroinitializer, align 8
@done = global i32 0
define ptr @worker(ptr %arg) {
entry:
  %a = call i32 @pthread_mutex_lock(ptr @m)
  store i32 10, ptr @done
  %s = call i32 @pthread_cond_broadcast(ptr @cv)
  %b = call i32 @pthread_mutex_unlock(ptr @m)
  ret ptr null
}
define i32 @main() {
entry:
  %t = alloca i64
  %i0 = call i32 @pthread_cond_init(ptr @cv, ptr null)
  %a = call i32 @pthread_mutex_lock(ptr @m)
  %r = call i32 @pthread_create(ptr %t, ptr null, ptr @worker, ptr null)
  %d0 = load i32, ptr @done
  %z = icmp eq i32 %d0, 0
  br i1 %z, label %wait, label %go
wait:
  %w = call i32 @pthread_cond_wait(ptr @cv, ptr @m)
  br label %go
go:
  %d = load i32, ptr @done
  %b = call i32 @pthread_mutex_unlock(ptr @m)
  %i = load i64, ptr %t
  %j = call i32 @pthread_join(i64 %i, ptr null)
  %v = add i32 %d, 1
  ret i32 %v
}"

-- `det` and every schedule seed wake `main` by the broadcast only; some oracle seed wakes it
-- spuriously, in the same records' modes.
#guard val (run condIfSrc) == "11" &&
  (List.range 8).all fun n => val (run condIfSrc (.sched (n + 1))) == "11"
#guard (run condIfSrc (.seed 3)).mode == "oseed:3"
#guard (List.range 16).any fun n => val (run condIfSrc (.seed (n + 1))) == "1"
#guard (List.range 16).all fun n => val (run condIfSrc (.seed (n + 1))) ∈ ["1", "11"]
-- `--outcomes` on a threaded module samples the seeds: both outcomes.
#guard ((run condIfSrc (.outcomes 16)).outcomes.getD []).length == 2

/-- `write_only_race` (bench card F9): `main` does not check `pthread_create`'s result and joins
the id it reads back from `%t`. -/
def worSrc : String := thrDecls ++ "
@x = global i32 0, align 4
define i32 @main() {
entry:
  %t = alloca i64, align 8
  %call = call i32 @pthread_create(ptr noundef %t, ptr noundef null, ptr noundef @w, ptr noundef null)
  store i32 2, ptr @x, align 4
  %0 = load i64, ptr %t, align 8
  %call1 = call i32 @pthread_join(i64 noundef %0, ptr noundef null)
  ret i32 0
}
define internal ptr @w(ptr noundef %p) {
entry:
  store i32 1, ptr @x, align 4
  ret ptr null
}"

-- The main thread's list: a `1` at `pthread_create`'s choice makes it fail, `%t` holds an
-- unspecified value (POSIX: "undefined"; the oracle's, `0` here), and joining it is UB (an oracle
-- sweep finds the position).
#guard val (run worSrc) == "0"
#guard (List.range 24).any fun i =>
  (run worSrc (.list (List.replicate i 0 ++ [1]) [])).ubMessage ==
    some "pthread_join: 0 is no thread's id"
-- `pthread_create` succeeds under every seed.
#guard (List.range 16).all fun n => val (run worSrc (.seed n)) == "0"
-- Some fail seed fails it.
#guard (List.range 64).any fun n =>
  (run worSrc (.fail n failRate)).ubMessage == some "pthread_join: 0 is no thread's id"

/-- A module that declares a thread-library function but never spawns: its one thread runs each
seed as a module without threads does, here the same module with another external declaration in
its place (one placement each, so the same positions). -/
def thrFreezeSrc : String := "declare i64 @pthread_self()\n" ++ freezeSrc

/-- `thrFreezeSrc` with an external function that is no thread-library function. -/
def extFreezeSrc : String := "declare i64 @ext_self()\n" ++ freezeSrc

#guard (List.range 8).all fun n =>
  outc' (run thrFreezeSrc (.seed n)) == outc' (run extFreezeSrc (.seed n)) &&
  outc' (run thrFreezeSrc (.fail n 2)) == outc' (run extFreezeSrc (.fail n 2)) &&
  outc' (run thrFreezeSrc (.layout n)) == outc' (run extFreezeSrc (.layout n))
-- The environment seeds are not per thread.
#guard (run thrFreezeSrc (.envSeed 1)).verdict == "unsupported"

/-! ## `--outcomes` -/

/-- The outcomes of `--outcomes k`: `(value, modes)`. -/
def outs (src : String) (k : Nat := 3) (fuel : Nat := 10000) : List (String × List String) :=
  ((run src (.outcomes k) fuel).outcomes.getD []).map fun (o, ms) =>
    ((o.lookup "value").map JVal.render |>.getD "", ms)

-- The `det` record keeps its fields; the outcomes follow.
#guard old7 (run freezeSrc (.outcomes 3)) == old7 (run freezeSrc)
#guard (outs freezeSrc).map (·.2) == [["det"], ["oseed:1"], ["oseed:2"], ["oseed:3"]]
#guard (outs freezeSrc).map (·.1) == "0" :: seedVals freezeSrc
-- Equal outcomes are merged, their modes kept in order.
#guard outs heapSrc == [("5", ["det", "oseed:1", "oseed:2", "oseed:3"])]
#guard ((run heapSrc (.outcomes 2)).render.splitOn "\"outcomes_complete\": false").length == 2
-- No seed after a `det` run that exhausted its fuel.
#guard outs spinSrc (fuel := 1000) == [("null", ["det"])]
-- The JSON of an outcome.
#guard (run heapSrc (.outcomes 1)).render.endsWith
  "\"outcomes\": [{\"verdict\": \"ret\", \"value\": 5, \"stdout\": \"\", \"ub_message\": null, \"modes\": [\"det\", \"oseed:1\"]}], \"outcomes_complete\": false}"

/-! ## Replays -/

/-- A record's outcome and choice counts, its mode aside. -/
def outc (r : Record) : String × Option (Nat × Nat × Nat) :=
  ((JVal.obj (r.outcome ++ [("detail", optStr r.detail)])).render, counts r)

/-- Seed `n`'s first `64` internal answers, more than any program here reads. -/
def seedList (n : Nat) : List Nat := (List.range 64).map (seedAnswers n)

/-- An external function's result returned. -/
def extSrc := "declare i32 @ext()\ndefine i32 @main() {\n  %r = call i32 @ext()\n  ret i32 %r\n}\n"

#guard (run freezeSrc (.list [0] [0])).mode == "list"
-- Zero answers: `det`'s outcome.
#guard [retSrc, freezeSrc, heapSrc, branchySrc].all fun src =>
  outc (run src (.list [0] [0])) == outc (run src)
-- A seeded run, replayed from the internal answers it read.
#guard [freezeSrc, uninitSrc, vecSrc, heapSrc, newSrc, branchySrc].all fun src =>
  (List.range 8).all fun n => outc (run src (.list (seedList n) [])) == outc (run src (.seed n))
-- An `--env-seed` run, replayed from its environment answers.
#guard (List.range 8).all fun n =>
  outc (run extSrc (.list [] ((List.range 256).map (envSeedAnswers n)))) ==
    outc (run extSrc (.envSeed n))
-- Every environment answer `3` (`EnvAct.ofAnswer`: abort).
#guard val (run extSrc (.list [] (List.replicate 16 3))) == "\"abort\""

/-! ## Declared globals -/

/-- `main(argc, argv)` returning `@counter + 100 * argc`: `@counter` is a declaration, whose
contents are the environment's (`IR.initModule`). -/
def declaredSrc : String := "
@counter = external global i8
define i32 @main(i32 %argc, ptr %argv) {
  %c = load i8, ptr @counter
  %z = zext i8 %c to i32
  %h = mul i32 %argc, 100
  %r = add i32 %h, %z
  ret i32 %r
}
"

-- The mode's first environment answer fills `@counter`; the start state (`argc = 1`) follows it.
#guard val (run declaredSrc) == "100"
#guard val (run declaredSrc (.list [] [5])) == "105"

/-! ## The command line -/

def cli (args : List String) : Option (Nat × String × List String) :=
  (parseArgs {} args).toOption.map fun c =>
    (c.fuel, (match c.mode with
      | .det => "det" | .seed n => s!"seed {n}" | .outcomes k => s!"outcomes {k}"
      | .envSeed n => s!"env seed {n}" | .sched n => s!"sched {n}"
      | .list i e => s!"list {i} {e}" | .fail n k => s!"fail {n} {k}"
      | .layout n => s!"layout {n}"), c.files.toList)

#guard cli ["a.ll", "b.ll"] == some (10000000, "det", ["a.ll", "b.ll"])
#guard cli ["--fuel", "5", "--outcomes", "3", "a.ll"] == some (5, "outcomes 3", ["a.ll"])
#guard cli ["a.ll", "--oracle-seed", "7", "b.ll"] == some (10000000, "seed 7", ["a.ll", "b.ll"])
#guard cli ["--oracle-seed", "1", "--outcomes", "3", "a.ll"] == none
#guard cli ["--outcomes", "x", "a.ll"] == none
#guard cli ["--sched-seed", "4", "a.ll"] == some (10000000, "sched 4", ["a.ll"])
#guard cli ["--env-seed", "4", "a.ll"] == some (10000000, "env seed 4", ["a.ll"])
#guard cli ["--env-seed", "4", "--oracle-seed", "1", "a.ll"] == none
#guard cli ["--oracle-list", "1,2,3", "a.ll"] == some (10000000, "list [1, 2, 3] []", ["a.ll"])
#guard cli ["--env-list", "4", "--oracle-list", "1", "a.ll"] ==
  some (10000000, "list [1] [4]", ["a.ll"])
#guard cli ["--oracle-list", "1", "--env-list", "4,0", "a.ll"] ==
  some (10000000, "list [1] [4, 0]", ["a.ll"])
#guard cli ["--oracle-list", "1", "--oracle-list", "2", "a.ll"] == none
#guard cli ["--env-list", "1", "--env-list", "2", "a.ll"] == none
#guard cli ["--oracle-list", "1", "--oracle-seed", "2", "a.ll"] == none
#guard cli ["--outcomes", "2", "--env-list", "1", "a.ll"] == none
#guard cli ["--oracle-list", "", "a.ll"] == none
#guard cli ["--oracle-list", "1,x", "a.ll"] == none
#guard cli ["--fail-seed", "4", "a.ll"] == some (10000000, "fail 4 16", ["a.ll"])
#guard cli ["--fail-rate", "3", "--fail-seed", "4", "a.ll"] == some (10000000, "fail 4 3", ["a.ll"])
#guard cli ["--fail-seed", "4", "--fail-rate", "3", "a.ll"] == some (10000000, "fail 4 3", ["a.ll"])
#guard cli ["--fail-rate", "3", "a.ll"] == none
#guard cli ["--fail-seed", "4", "--fail-rate", "0", "a.ll"] == none
#guard cli ["--fail-seed", "4", "--oracle-seed", "1", "a.ll"] == none
#guard cli ["--layout-seed", "9", "a.ll"] == some (10000000, "layout 9", ["a.ll"])
#guard cli ["--layout-seed", "9", "--outcomes", "2", "a.ll"] == none
#guard (parseArgs {} ["--help"]).toOption.map (·.action matches .help) == some true
-- The environment seed's answers are sparse and small.
#guard (List.range 64).all fun i => envSeedAnswers 3 i < 1024
#guard ((List.range 256).filter (envSeedAnswers 3 · != 0)).length < 64

end LLVM2Lean.Tests.InterpCli.Oracle
