import LLVM2Lean.Frontend
import LLVM2Lean.Frontend.Elab
import LLVM2Lean.IR.Syntax.Wf
import LLVM2Lean.IR.Sem.Exec
import LLVM2Lean.IR.Sem.Sys.Start
import FVM.Core.Trace.Exec
import LLVM2Lean.IR.Progress.Detect
import LLVM2Lean.IR.Concurrency.Launch
import LLVM2Lean.IR.Concurrency.Bind.RuleLaunch
import LLVM2Lean.IR.AliasMd.Tiers
import LLVM2Lean.IR.Sjlj.Exec

/-!
# `llvm2lean-run`: the differential-testing interpreter

(docs: fidelity, "llubi as the reference oracle"; fidelity, "Seeded runs of the interpreter")

`llvm2lean-run [--fuel N] [--max-mem N] [--oracle-seed N | --env-seed N | --sched-seed N |
--fail-seed N [--fail-rate K] | --layout-seed N | --outcomes K | [--oracle-list A,B,...]
[--env-list A,B,...]] [--nan-default preferred|propagate] [--fp-reads always|several]
[--require-target] [--require-no-alias-md] [--gpu] [--launch GRID:BLOCK[:DYN] …] [--races]
[--race-rule] [--race-rule-rounds N] [--race-rule-extension N] [--relaxed] [--stdin FILE]
[--os-config FILE] [--os-replay FILE] FILE.ll...` runs each
file's `main` (with `--launch`, its kernel, *GPU launches* below) and
prints one JSON Lines record per file, in the schema of `scripts/difftest/README.md` (`file`,
`mode`, `verdict`, `value`, `stdout`, `ub_message`, `detail`), with the fields below added.
`llvm2lean-run --help` prints the options (`usage`). Every run is exact unless `--relaxed` is given:
the exact `noalias` check, and the alias metadata judged (*The default run: exact*, below).

**Modes.** Each mode runs at a fixed oracle, chosen before the run (*The seeded oracles*, below).
* By default, mode `det`: the zero oracle, llubi's `--deterministic` mode.
* `--oracle-seed N`, mode `oseed:N`: the internal answers of seed `N` (`seedAnswers N`), a full
  pseudo-random 64-bit value at each position; environment answers are zero, as in `det`. Seed `0`
  is a seed like any other, not `det`.
* `--env-seed N`, mode `eseed:N`: internal answers zero, as in `det`, and the environment
  answered by seed `N` (`envSeedAnswers`): mostly zero, with a sparse pseudo-random answer, so
  that external functions write, free, exit, abort, spin and call back. Not an llubi mode (llubi
  rejects unknown external functions); it compares our own semantics across versions.
* `--fail-seed N [--fail-rate K]`, mode `fseed:N` (`fseed:N:K` for a rate other than 16): the
  internal oracle answers `1` at about one position in `K` (default 16) and `0` elsewhere
  (`failAnswers`); environment answers are zero. Answer `1` takes the exceptional branch of every
  two-valued internal choice: an allocation fails (`malloc` returns null, `operator new` is
  `unsupported`, an exception allocation traps), `pthread_create` returns `EAGAIN`, a condition
  wait wakes spuriously, a weak `cmpxchg` fails. Elsewhere it is the value `1` of a `freeze`, the
  second floating-point candidate, or the address `1`, taken only by a block aligned to 1. Not an
  llubi mode (llubi's allocations never fail).
* `--layout-seed N`, mode `lseed:N`: at about half the positions an address-like answer, nonzero,
  a multiple of 4 and below `2^46` (`layoutAnswers`), which every block aligned to 4 or less takes
  as its address, and seed answers elsewhere: blocks land at pseudo-random addresses, in any
  order. Not an llubi mode and not in `--outcomes`, so that the seeded records stay comparable:
  programs whose result depends on the layout (pointers of distinct objects compared, an address
  printed or truncated) are sampled on purpose.
* `--oracle-list A,B,...` and `--env-list A,B,...`, mode `list`: a replay. The internal oracle
  answers `A`, `B`, ... in order and the environment its own list in order, zero past each list's
  end (`Orc.ofList`); either list alone leaves the other oracle zero. A run reads each oracle's
  positions once, in order. Each machine step reads its oracle only at its counters
  (`mstep_tickRead`, `IR/Concurrency/Bind/Ticks.lean`), so a step at `Orc.ofList` of the answers
  another step read (`Orc.record`) is that step again (`TickReadAt.replay`,
  `FVM/Core/Effects/Replay.lean`; docs: semantics, "Oracles"); the induction over a whole run is not
  written, so this mode replays a seeded run, or one of llubi's, from its answers as a check, not by
  a theorem. A finished run is the reference run at `Orc.ofList` (`Exec.run_done`). Each list is
  non-empty and given at most once; with no list the run is `det`. In a threaded module the lists
  are the main thread's (*Threaded modules*); unsupported for a launch.
* `--outcomes K`: the `det` record, plus `outcomes`, the distinct outcomes `{verdict, value,
  stdout, ub_message}` of the zero oracle and of seeds `1..K` (`oseed:1..K`), each with the
  `modes` that produced it, in order of first appearance, and `outcomes_complete: false`. The
  README's `outcomes` is the *complete* set of reachable outcomes; this one is a sample, so an
  oracle outcome missing from it is not a missing behaviour. Entries with verdict `timeout`,
  `unsupported` or `crash` are samples that produced no behaviour. No seed runs after a `det` run
  that exhausted its fuel (`outcomes` is then the `det` outcome alone): each would cost as much,
  and a `timeout` of ours is inconclusive whatever the sample.

**Threaded modules.** A module that declares a thread-library function (`pthread_create`,
`pthread_join`, `pthread_exit`, `pthread_self`, the mutex and condition-variable functions and the
three `__cxa_guard` functions, `ThreadFn.all`; `Module.threaded`) runs in the pool of threads
(`IR/Concurrency/Thread.lean`) under sequential consistency, by the fuelled pool loop
(`runPoolN`, sound for a finished run, `runPoolN_done`); the fuel counts pool steps, each one
machine step of one thread. A threaded module runs over the registry of live rooted activations
(`runPoolRN`, docs: threads and GPU launches, "Activations across threads"), which also holds the
synchronisation objects initialised (`Reg.objs`): an initialisation of a live mutex or condition
variable, and a use of one never initialised, of a copy or of a destroyed one, are UB whether or not
the module declares `pthread_create`, an all-zero object under the label `sync-zero-initialiser`
(`--assumptions`). In a module that declares `pthread_create` an activation's `noalias`, `nofreeobj`
and parameter `nofree` limits bind the other threads' accesses and frees while it is live, a
`captures` root of another thread's live call is live, and the pointers the environment holds are
one set for the process. `--races` and `--race-rule` run their logging heaps over it too
(*Races*). **The record runs with no race rule**: its result is LangRef's only for a race-free run,
since a racing read gets the interleaving's value where LangRef's race rule makes it `undef`;
`--race-rule` runs the rule (a runner's verdict, not a claim of the semantics; docs: fidelity,
"Verdicts of runners and facades"). The pool's oracle (`POrc`, `Mode.porc`) gives each thread its
own internal and environment oracles and the scheduler its answers. Under `det` and `--sched-seed N`
every thread reads the zero oracle and the scheduler seed `N`'s answers (`POrc.ofSeed`): seed `0`,
mode `det`, picks the ready thread created first; `--sched-seed N`, mode `sched:N`, picks
pseudo-randomly. Under `--oracle-seed N`, `--fail-seed N` and `--layout-seed N` thread `t` reads the
mode's answers of seed `threadSeed N t`, which is `N` for the main thread, and the scheduler seed
`N`'s (`porcSeeded`): spurious wake-ups and weak `cmpxchg` failures then happen on the paths that
read an answer of the exceptional kind, and a module that declares no `pthread_create` runs its one
thread at seed `N`'s answers, as a sequential module runs (`runThreads_seq`). `--oracle-list`
and `--env-list` are the main thread's lists, the other threads at the zero oracle, under the
schedule of `det`.
`--outcomes K` samples `det` and `oseed:1..K`. `--env-seed` is `unsupported` for a threaded module.
In a module that declares `pthread_create` the main thread's return ends the
process (`exit` with its result, the other threads stopped); a module that declares only other
thread-library functions runs its one thread as the sequential run does (`runThreads_seq`): its
return is `ret`, and a wait nothing can end (its one thread waiting on a predicate that fails of
the heap, which no other thread can change) is read as the pool's stop, `timeout` with detail
`deadlock`: the semantics' run never ends, and the driver stops there (`runPoolRNL`, `loneWait`). A join fault (a self-join, a join of a thread not created or joined already) is `ub`; a
stop with every thread blocked or finished but the main thread is `timeout` with detail
`deadlock`. A module without
thread-library declarations runs as before:
the pool of its one thread is its sequential run (`runSetup_single`), and `--sched-seed N` is
`det` under another mode name.

**Races** (`--races`, `--race-rule`; threaded modules and GPU launches, the schedules above). **Both report on the
schedules run, not on the program: they are samples, not proofs.** A race not found may happen
under a schedule not run, and a verdict under the rule is that schedule's run's, not every run's;
`races_complete: false` says so, as `outcomes_complete: false` does. Each schedule's run is also
run, at the same pool oracle, over the poisoning heap (`IR/Concurrency/Bind/RuleRun.lean`): the
logging heap, which logs each access with its thread, mode and location, with a set of reads that
read poison, and in a threaded module the registry of live rooted activations, as the record
(*Threaded modules*; `pRunRWith`, `ruleRunRWith`), so that the registry's UB ends every run under
the rule as it ends the record. Its content requests are `Mem`'s and its `memory(...)` exemption the
record's (in a module that spawns, both tell a thread's stack blocks by its frames from the run's
start, `WithReg.ownFrames`, `LogHeap.ownFrames`, docs: threads and GPU launches, "A call's own
allocas across threads"), so with no read poisoned it is the record's run, unless it meets an
`unordered` access in a module that spawns, which it refuses (`unsupported`); a run that ends
otherwise adds `races_detail` under `--races`, with its end. Happens-before is LangRef's
(`c46feed:4109-4117`, `:4260-4266`), computed by vector clocks over the log (`ruleAccs`): program
order, spawns and joins, a barrier phase's arrivals before its leaves, and synchronises-with from a
release write (or an atomic write after a release fence, or an update continuing the release
sequence of the write it reads) to an acquire read (or an acquire fence after the atomic read) that
reads it, only between accesses of the exact same bytes: a read of another extent than the write it
reads acquires nothing from it, an update of another extent continues no release sequence, and the
two race. The logging heap's own judgement (`scRaces`, `IR/Concurrency/LogHeap.lean`) is the same
pass (`hbAccs`, `FVM/Libraries/Memory/Races/Hb.lean`) with no read poisoned.
* `--races` adds `races`: each pair of accesses that race (`rulePairs`: overlapping bytes, one a
  write, one not atomic or the two of different extents, neither before the other) as `first` and
  `second`, the earlier and the later in the run: thread (`Tid.enc`, as in `detail`), `access`
  (`read`, `write`, `update`), `mode` (`na` or the ordering), `object` (the global's name, `null`
  for another block), `block`, `offset`, `size`, and `log_pos`, the access's position in the log
  of the first run that had it; the pairs with the same threads, kinds, modes and locations are
  one entry, with their `occurrences` and the `modes` (schedules) whose run had them.
* `--race-rule` adds `race_rule`, the first schedule's run under the rule (`ruleRunWith`, over the
  registry `ruleRunRWith`): run, poison the reads that race, run again until the poisoned reads are
  the run's racing reads (at most six runs, `--race-rule-rounds N` for `N`). Each run is silent
  (`pRunSilWith`): a thread whose move ends in UB is silenced and the other threads go on, as
  letter-first, the reference judgement after UB, has it (`LetterFirst.Reports`, docs: memory model
  and atomic orderings, "What follows undefined behaviour"), so that a write after the UB that races
  with a read before it is judged; an exit ends the run, and the fuel bounds it all. A finished run
  is a letter-first run of the pool program over the poisoning heap from a start that holds its
  poisoned reads (`pRunSilWith_done`, `pRunRSilWith_done`), not of the program the LLVM bindings
  under the rule judge (`llvmPoison`, over the guessing heap): no theorem ties its verdict to their
  model, so it is a sample of the rule (`IR/Concurrency/Bind/RuleRun.lean`, *What a run is tied
  to*). At most `--race-rule-extension N` pool steps
  (default 100000, `ruleExtension`) follow the first UB: a thread waiting for one silenced spins
  until then, and the run is cut there (`extension_cut: true` when a run was). A cut run is a prefix
  of the uncut one: it can miss a racing write, so fail to reach a fixpoint (`unsupported`), never
  make defined what the uncut run makes UB. The outcome is the first fault's, also when the
  fuel ran out after it, as a record's (`verdict`, `value`, `stdout` up to that fault,
  `ub_message`, `detail`), with the threads silenced (`silenced`, by `Tid.enc`, in the order of
  their UB), whether a run was cut (`extension_cut`), the reads it poisoned (`poisoned`, as `races`' accesses: loads,
  `memcpy`/`memmove` sources and `byval` copies read poison bytes; a racing C string read,
  `realloc` read or failed compare-exchange makes the run `unsupported`), the racing
  read-modify-writes (`racy_other`, not poisoned, so a UB their poison would cause is missed, as
  `detail` then says), `rounds`, and
  `fixpoint`. No fixpoint is `unsupported`. Two atomic accesses of different extents race (LangRef
  `c46feed:4138-4146`), and an `unordered` access in a module that spawns is `unsupported` (the
  models would give it a coherence LangRef does not); both under `--races` too. Under
  `--outcomes`, `race_rule_outcomes` groups the outcomes under the rule of every schedule run, as
  `outcomes`. A racy read the program does not use reads poison and changes nothing; a racy read
  it prints is UB at `printf`'s `noundef` argument. When a faulting move of a run logged a memory
  access, the fixpoint is run under each reading of what such a move keeps (`ruleFixReadings`: the
  whole log, the move's writes dropped, its accesses dropped), listed in `readings` with their
  verdicts; when their outcomes differ (not all UB, nor one outcome) the verdict is `unsupported`,
  no claim (docs: readings of LangRef, "What a faulting instruction keeps").
A module without threads has one thread, whose accesses never race: `races` is empty with
`races_complete: true`, and `race_rule` is the record's run with no read poisoned. What the log
leaves out (`printf`'s format reads, the environment step, the access policy's poison writes,
LogHeap's module doc) is not judged, and an access is located by its bytes, not by its
instruction. With `--launch` (*GPU launches*) both options run the launch again over the
poisoning heap (`pLaunchWith`, `ruleLaunchWith`), as the same schedule, oracle and arguments:
`races`, and `race_rule` as a launch's record (`detail` with the buffers' bytes, `__` for a poison
byte). Its happens-before has the host's spawns and joins of the launched threads and each group's
barrier: every arrival at a phase happens before every leave of it, so a group's accesses on either
side of a barrier never race, while two groups, whose barriers are distinct, are ordered by atomics
alone.

**GPU launches** (`--gpu --launch GX[,GY[,GZ]]:BX[,BY[,BZ]][:DYN]`, docs: threads and GPU launches,
"A launch"). Each file's kernel (`--kernel NAME`, else its first) runs in a launch of that
configuration (`IR/Concurrency/Launch.lean`): the pool run of the launch (`runLaunchN`, sound for a
finished run, `runLaunchN_done`), the host's environment answering the configuration, then the bytes
of the `externally_initialized` globals (zeros, or with `--launch-init written` the bytes of their
written initialisers, as the host would copy them, `launchEnvBytes`). Each pointer parameter gets a
fresh zero-filled buffer of `--launch-buf N` bytes (256 by default) in global memory, each integer
one the next of `--launch-ints A,B,...` (zero past the list), a floating-point one `+0.0`
(`launchArgs`). Schedules: `det` and `--sched-seed N`; other modes are `unsupported`. A launch
whose threads all end is `ret` with value `0` and detail `buffers: ` and the buffers' final bytes
in hexadecimal (`__` poison, `pp` a pointer's byte); a configuration outside PTX's limits or the
kernel's `reqntid`/`maxntid` is verdict `launch-failure` with its reason (`LaunchCfg.failure?`), not
a return and not UB; a thread's UB is `ub`, its thread named in `detail`. A kernel that calls
the barrier gets one strict barrier per group: threads of a group at different barrier calls are
`ub` (`barrier …: thread …'s operation failed`); a thread that returns while another waits at one,
or arrives after one has returned, is `ub` with that message too (`BarFail.exit`: PTX's `.aligned`
makes it undefined, `barRecord`). **The launch's record runs under sequential consistency, with no
race rule**: its
result is LangRef's only for a race-free kernel; a racing read gets the interleaving's value where
LangRef makes it `undef`, so a racy kernel's UB through that read is missed there. `--races` and
`--race-rule` add the launch's data races and its run under the rule, where that read is poison
(*Races*): samples of one schedule, not proofs. Without `--launch` nothing changes: x86-64 modules
run as before.

**The pipeline**, and the `stage` field naming the step that produced the record:
`parseModuleBytes` (`parse`) → `Elab.elabModuleAA`, the module and its alias table (`elab`;
under `--relaxed`, `elaborate`, the module alone) → `Module.wf`, then the table's check against
the module (`AATable.check`, which `--relaxed` skips) (`wf`) → the file's `; ORACLE-ARGS:` flags,
`main` and its arguments, and the machine of `sem` run by the fuelled driver `Exec.run` (`run`;
`prepare`). A rejection at `parse`, `elab` or `wf` means the module was rejected statically:
invalid IR, or a construct the front end or the checker does not accept; `stage` says where, not
why, and the verdict stays `unsupported`. Every later `unsupported` is `run`: a flag we do not
model, no `main`, or a construct met while running. The flags are read after the checker, so a
module that is both invalid and asks for an unmodelled flag reports its invalidity.

**What a finished run is.** The run is the program's (`IR.runProgram`): the module linked with the
C library's start file and data (`Start.link`), from its start function, which calls `main`. Its
setup is `mainSetup` of the linked module (`Exec.callSetup` of the start function, no argument).
`Exec.run_done` is stated for every oracle, so a finished run, seeded or not, is the reference run
`runSetup` of *this* setup at the oracle it ran at: the mode's fixed oracle (`Orc.zero` for `det`;
*The seeded oracles*, below) with llubi's start state read first, after the declarations'
contents, and the link's own placements answered `0` (`withStart`). Standard output is the bytes
of the trace's `out 1` events (`Exec.stdout`), and the fields of *Output and input* are the
trace's other `out` and `inp` events, so `run_done` covers them too. The configuration is not the
reference one:
`Opts.cfg` sets the interpreter-only caps `SemCfg.heapLimit` and `SemCfg.bulkLimit`, the
floating-point configuration `SemCfg.fp` of `--nan-default` and `--fp-reads` (the reference one
when both are absent), the opt-in target fact `ctype-signed-char` of `--ctype-signed-char`
(`SemCfg.ctypeSignedChar`, also given to the start link, off by default), and the `noalias` check:
exact (`SemCfg.noaliasExact`, `Opts.exact`) unless `--relaxed`; the theorems above are about that **capped** configuration. The heap cap is
off unless asked for: `--max-mem N` on the command line sets it to `N` bytes, and a file's
`--max-mem=N` flag (llubi's) overrides that. With the cap off, a `malloc` does not sum the live heap
blocks (`Libc.heapFits`). The differential-testing runner passes `oracle.py`'s cap for llubi,
256 MiB (`scripts/difftest/runner.py`), so that both interpreters run under the same cap. Neither
floating-point setting changes the set of behaviours, only which candidate the zero oracle picks and
which oracle positions a run reads (`FpCfg`). That the caps only select or remove behaviours (a
heap-cap failure is the reference run at an oracle whose `allocSucceeds` answer is `1`; a bulk cap
only adds `unsupported`) is argued, not proved: no lemma relates `SemCfg.heapLimit := some _` to the
reference `{}`. An `illFormed` outcome (a dynamic check the checker should have ruled out) or a
step that diverged is `crash`.

**Non-local jumps** (docs: non-local jumps, "Running and reporting a module that jumps"). A module that declares a jump primitive
(`Module.usesJumps`: `setjmp`, `longjmp` and their kin) runs, without threads, on the jump machine
(`IR/Sjlj/Exec.lean`): `runPJ` in place of `runP`, `runExactPJ` in place of `runExactP`, each tap
reading the configuration without its jump states (`Sjlj.cfgProj`). A finished run is the reference
run of the jump semantics (`Sjlj.ExecJ.run_done`, `runExactPJ_done`); a jump that leaves `main`'s
caller is `ub` (`Sjlj.endOf`). The `mustprogress` search is the plain machine's, so a jumping run
cut by its fuel is a `timeout`. A threaded module runs on the pool, over the plain semantics, where
the primitives are `unsupported`.

**The seeded oracles.** A run in any mode is `Exec.run` (a pool run, `runPoolN`) at a fixed oracle
chosen before it starts, so by `Exec.run_done` (`runPoolN_done`), stated for every oracle, a
finished run is the reference run at that oracle, with no premise about the path it took. Seed
`N`'s internal answers are splitmix64 over positions (`seedAnswers N`), a full 64-bit value at
each position; `--fail-seed` answers `1` sparsely (`failAnswers`), `--layout-seed` mixes in
address-like answers (`layoutAnswers`). The start link's own placements answer `0` and read none
of them (`withStart`), so each of the program's choices reads the answer it read before the link.
Seed answers reach every step, the steps of environment
frames (`envStep`) included:
* the success of a built-in's allocation (`allocSucceeds`, `Eh.allocate`) and of `pthread_create`
  fails at answer `1` only, so under a seed it succeeds but for one value in `2^64`. llubi's
  allocations never fail, and a failure's UB (a null dereference) would satisfy `compare.py`'s
  "some outcome is UB" row and mask a UB we miss; `--fail-seed` explores the failures instead;
* a new block's address takes a full answer only when it passes `Layout.Static` (nonzero, aligned,
  below `2^47`), with probability about `2^-17` per placement, so the block takes the bump pointer
  after the newest block, as under `det`: the layout varies only under `--layout-seed`;
* a NaN candidate picked inside a built-in's step is the seed's choice, a behaviour of the
  semantics like any other.

**Output and input** (`stderr`, `outputs`, `inputs_used`; docs: library functions, "Output as
trace events"), after `ub_message`, from the trace as `stdout` is (`ioOf`): `stderr` is the output
to file descriptor 2 (`Exec.output`); `outputs` an object of the output to every other descriptor
but 1, keyed by its number in decimal, in the order of its first write; `inputs_used` an object of
the bytes the environment supplied to reads of each descriptor (`Exec.input`, the trace's `inp`
events), keyed the same way. Each is decoded as `stdout` is (`decodeOut`). The outcome compared with
llubi, which records standard output only, stays `{verdict, value, stdout, ub_message}`, so these
fields are reported, not compared, and an `outcomes` entry does not carry them. A UB of the exact
run cuts them at its step, as it cuts `stdout` (`exactVerdict`). The POSIX entry `read` reads a
descriptor: an outside stream's bytes are the environment's answers (`Sys.draw`), none at the zero
oracle. `--stdin FILE` gives standard input the file's bytes (`OsSource.stdin`): each read of
stream 0 takes the next `min(n, rest)` bytes, none at the end, and every other question stays the
oracle's. The answer is drawn from the numbers that draw it at the reference run (`Sys.src`), so
the run is the reference run at an oracle holding them; under `--env-list` they replace the list's
entries at those positions.

**Death by a signal** (`signal`; docs: library functions, "Allocation and the ends of the
program"), after `inputs_used`: the number of the signal whose default action ended the run, the
argument of the trace's last event if it is `signaled n` (`Event.signaled`), else `null`. A run of
`abort`, `std::terminate` or `__assert_fail` has `verdict` `ret`, `value` `abort` and `signal` `6`,
so a native run that the signal killed (exit status 134) compares as signal 6. Reported, not
compared with llubi's record.

**A recorded run** (`--os-replay FILE`, `Sys.Replay.parse`; format: `IR/Sem/Sys/Replay.lean`). The
file is a native run's system calls, as `scripts/difftest/osrec/osrec.c` records them: its start
line is the start (`--os-config`'s keys), and the main thread's calls, in order, answer every
question of the OS entries and check each call at its start (name and integer arguments), its
answers, the bytes it writes and its result. A mismatch is `unsupported`, its message starting
`os-replay:` and naming the record's line; calls left over at the end are not checked. Each answer
is drawn as `--stdin`'s are, so a replay is the reference run at an oracle holding the record's
answers. `--os-replay` excludes `--os-config`, `--stdin`, `--env-seed`, `--env-list` and
`--launch`.

**The OS start** (`--os-config FILE`, `parseOsConfig`). The first system call of a run installs the
process's start (`Sys.ensureStarted`): descriptors 0, 1 and 2 on outside streams 0, 1 and 2 (R8),
their modes and the process's ids drawn from the environment oracle, the zero oracle's being read
for 0 and write for 1 and 2, process 1, parent 0. `--os-config FILE` gives them instead
(`SemCfg.osStart`), as lines `KEY VALUE` (a `#` starts a comment): `stdin`, `stdout` and `stderr`
with `read`, `write` or `read-write`; `pid` (positive), `ppid`, `cwd`, `uid` and `gid` in decimal;
`umask` in octal, below `1000`. The configured start is one the oracle draws
(`Sys.startOf_answers`), so the run is the reference run at some environment oracle; the file sets
R8's start only, not other descriptors. The POSIX entries (`read`, `write`, `close` …),
`syscall()`, declaration kind `system-call`, and the raw entry (inline assembly's `syscall`, the
intrinsic `Intrinsic.syscall`) make system calls; the first one installs the start.

**Choice counts** (`internal_choices`, `alloc_choices`, `layout_choices`; `null` when the machine
never ran): the run's internal oracle reads, by kind, so that the harness can tell deterministic
runs from nondeterministic ones. The layout is read eagerly (docs: pointers, "Block addresses as
internal choices"): placing any block (a global, a function or block address, an `alloca`, a heap
block, a `byval` copy, a `stacksave` token) reads one internal answer, so the raw count
`St.ticks.int` is positive in every run. `layout_choices` is the number of blocks placed
(`Mem.blocks` is append-only: its final size, less the null block); `alloc_choices` the other
internal reads of environment steps, the success of the built-ins' allocations; `internal_choices`
the rest: `freeze`, NaN payloads, `fmuladd`, and every other value choice. A run with
`internal_choices = 0` read only placements and allocation successes. llubi's allocations always
succeed and its layout differs from every one of ours anyway (allowlist rule 3), so for the
comparison such a run is deterministic. A placement read whose allocation then fails (an oversized
`alloca`, a `malloc` over the heap cap) is counted with the value or allocation reads.

**Proof options** (none changes a default run).
* `--require-target`, `--require-no-alias-md`: the proof modes of the elaborator
  (`Elab.Options.requireTarget`, `Elab.Options.noAliasMd`). A module they reject is `unsupported`
  at stage `elab`.
* `--gpu`: the elaborator's GPU mode (`Elab.Options.gpu`): the `nvptx64` triple and data layout,
  and pointers in address spaces other than 0.
* `--emit-verified OUT FILE`: no run; writes the *verified module* of `FILE`, `strip M`
  (`Frontend.strip`: `M` without the alias metadata the elaborator drops), to `OUT` and prints
  `{file, emitted, sha256, bytes, stripped, build}`: the SHA-256 of the text written
  (`Frontend.verifiedDigest`), the count of each kind removed, and the commands that build it
  (`Frontend.buildRecipe`). A proof about `FILE` holds for a binary built from `OUT` that way, not
  from `FILE` (*The strip contract*, `Frontend/Strip.lean`). `FILE` must pass the front end in the
  proof mode `--require-target`, implied, and the checker (otherwise its stage's record, exit
  status 1); `OUT` is self-checked (`emitVerified`).
* `--assumptions FILE...`: no run; one static report per file of what a proof about it takes
  from outside the module (`assumptions`, `linkReport`).

**The default run: exact** (`runFileExact`, `runLaunchExact`; `--exact`, accepted, changes
nothing). Each file runs at `SemCfg.exact` (the exact `noalias` check, `Opts.exact`) with the caps
above, and its alias metadata is judged.
The front end returns the module's alias table (`Elab.elabModuleAA`), checked against the module
(`AATable.check`; a rejection is stage `wf`), and the run's tap folds each completed step's record
(`AARec.of`) as the judgement does (`IR/AliasMd/Tiers.lean`): on a finished run, at every oracle,
the tap counts no violation exactly when the judgement of the run holds (`runExactP_done`,
`AAOkFrom`), and a violation counted on a run cut by its fuel refutes it (`runExactP_outOfFuel`).
The violations are sorted into tiers. UB for every pair of tagged accesses on a common byte whose
tags are `noalias` (LangRef `c46feed:7598-7600`: every pair of memory accesses, loads included;
LICM acts on two stores, `corpus/llvm-readings/c78-tbaa-two-stores.ll`), reported with the last
write when a load reads a byte whose last write is, provably, such a store. A `!tbaa.struct` copy
with gaps is terminal `unsupported`: its gap bytes are unspecified, and the base run's copy of them
is one of the values every reading allows. Every other violation (a `noalias` pair with a call's
access, a pair whose tags' relation depends on a reading, a kind not judged yet, the constant flag,
a tag on a call) is pending `unsupported`. After either, the run goes on, and a later UB is UB under every reading. The verdict: `ub` if a UB pair occurs
(the standard output up to its step, `ub_message` starting `tbaa:`); otherwise the base run's
`ub`, `crash` or `unsupported`; otherwise `unsupported` if a terminal or pending violation occurred
(`detail` starting `alias metadata:`, the terminal one named first); otherwise the base record.
The record gets an `alias` object: `judged` (the statements with alias metadata), `verdict` (`none`,
`ub`, `terminal`, `pending`, or `module`), `first` and `ub` (the first violation and the UB pair,
each with its `tier`, its statement `at` (`function`, `block`, `index`), for a pair its `block`,
`offset`, the `earlier` and `later` tags `!N` and their `relation`, for UB the `last_write`'s
statement, otherwise the `reason`), `pending` (at most eight, distinct by statement and reason) with
`pending_count`, `violations` (the judgement's count) and `complete` (false when the run was cut or
stuck). A module with no statement to judge runs as `--relaxed` does, at the exact configuration. A
threaded module, or a launch, with a statement to judge is `unsupported` (verdict `module`): the
threads' accesses are not judged yet. The differential tests run the default.

**The relaxed run** (`--relaxed`; `runFile`, `runLaunchFile`), for comparison. The alias
metadata is dropped unjudged, as `Frontend.strip` drops it,
the `noalias` check is the relaxed one (`Opts.exact` off), and the record has no `alias` object.
Its answers are about the module without its alias metadata, under a `noalias` check that
removes UB the exact one finds (docs: attributes and operand bundles, "noalias as a caller
assumption"): a `ret` there is no claim about the module as given.

A run that exhausts its fuel is a `timeout`, unless the `mustprogress` detector proves UB: from the
last configuration it searches a silent cycle (at most `mpFuel` steps, `Exec.mpAfter`), and a cycle
whose shallowest activation owes progress, or stays in a loop that owes progress
(`llvm.loop.mustprogress`), is a `mustprogress` violation of the capped run (`Exec.mpAfter_sound`,
docs: termination and progress, "The detector"), reported as `ub` with a message starting
`mustprogress:`. A cycle whose only steps that may count as progress are atomic accesses or fences
that not every reading counts (`monotonic`, `unordered`, a fence, a single-thread scope:
`IR.progAt`), or that stays in a loop whose latches disagree on its loop identifier
(`IR.Module.mpOpen`), is `unsupported` (`Exec.mpAfterU`, searched only in a module where the
readings may differ, `mpReadingsMayDiffer`); one with an access that may synchronise is no
violation. llubi does not check `mustprogress`, so it times out on such files; `compare.py` pairs
any `timeout` as inconclusive. The detector compares whole configurations, oracle counters included,
so a cycle through an environment frame (which reads an answer) is never seen, even at the zero
oracle.
-/

namespace LLVM2Lean.Interp

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.Frontend

/-! ## JSON -/

/-- A JSON string literal. Control characters are escaped; other characters are copied. -/
def jsonStr (s : String) : String := Id.run do
  let mut out := "\""
  for c in s.toList do
    out := match c with
      | '"' => out ++ "\\\""
      | '\\' => out ++ "\\\\"
      | '\n' => out ++ "\\n"
      | '\r' => out ++ "\\r"
      | '\t' => out ++ "\\t"
      | c =>
        if c.toNat < 0x20 then
          let h := Nat.toDigits 16 c.toNat
          out ++ "\\u" ++ String.ofList (List.replicate (4 - h.length) '0' ++ h)
        else out.push c
  return out.push '"'

/-- A JSON value of the record. -/
inductive JVal where
  | str (s : String)
  | num (n : Nat)
  | bool (b : Bool)
  | null
  | arr (vs : List JVal)
  | obj (fields : List (String × JVal))

mutual

def JVal.render : JVal → String
  | .str s => jsonStr s
  | .num n => toString n
  | .bool b => toString b
  | .null => "null"
  | .arr vs => "[" ++ JVal.renderList vs ++ "]"
  | .obj fs => "{" ++ JVal.renderFields fs ++ "}"

/-- Comma-separated values. -/
def JVal.renderList : List JVal → String
  | [] => ""
  | [v] => v.render
  | v :: vs => v.render ++ ", " ++ JVal.renderList vs

/-- Comma-separated `"key": value` members. -/
def JVal.renderFields : List (String × JVal) → String
  | [] => ""
  | [(k, v)] => jsonStr k ++ ": " ++ v.render
  | (k, v) :: fs => jsonStr k ++ ": " ++ v.render ++ ", " ++ JVal.renderFields fs

end

def optStr : Option String → JVal
  | some s => .str s
  | none => .null

/-- The step of the pipeline that produced a record (module docstring). -/
inductive Stage where
  | parse
  | elab
  | wf
  | run
  deriving DecidableEq, Repr

def Stage.name : Stage → String
  | .parse => "parse"
  | .elab => "elab"
  | .wf => "wf"
  | .run => "run"

/-- The internal oracle reads of a run, by kind (module docstring, `Tally.choices`). -/
structure Choices where
  /-- `internal_choices`: reads that neither place a block nor decide a built-in's allocation. -/
  value : Nat
  /-- `alloc_choices`: the other reads of environment steps. -/
  alloc : Nat
  /-- `layout_choices`: blocks placed. -/
  layout : Nat
  deriving DecidableEq, Repr

/-- An outcome in the sense of `scripts/difftest/README.md`, as JSON fields: what `compare.py`
compares. -/
abbrev OutcomeJ := List (String × JVal)

/-- What a record shows of a run's output beyond standard output, of its input and of its death by
a signal (module docstring, *Output and input*, *Death by a signal*). -/
structure Io where
  /-- `stderr`: the output to file descriptor 2. -/
  stderr : String := ""
  /-- `outputs`: the output to each descriptor other than 1 and 2, in the order of its first
  write. -/
  outputs : List (Nat × String) := []
  /-- `inputs_used`: the input read from each descriptor, in the order of its first read. -/
  inputs : List (Nat × String) := []
  /-- `signal`: the number of the signal whose default action ended the run (the trace's last event,
  `Event.signaled`), if one did. -/
  signal : Option Nat := none
  deriving DecidableEq, Repr

/-- The record's fields of `io`, in this order. -/
def Io.fields (io : Io) : List (String × JVal) :=
  let obj (l : List (Nat × String)) : JVal := .obj (l.map fun (d, s) => (toString d, .str s))
  [("stderr", .str io.stderr), ("outputs", obj io.outputs), ("inputs_used", obj io.inputs),
   ("signal", match io.signal with | some n => .num n | none => .null)]

/-- One record of `scripts/difftest/README.md`, with the fields of the module docstring. -/
structure Record where
  file : String
  mode : String := "det"
  verdict : String
  value : JVal := .null
  stdout : String := ""
  ubMessage : Option String := none
  /-- The output beyond standard output, and the input (*Output and input*). -/
  io : Io := {}
  detail : Option String := none
  stage : Stage := .run
  choices : Option Choices := none
  /-- `--outcomes`: the distinct sampled outcomes, each with the modes that produced it. -/
  outcomes : Option (List (OutcomeJ × List String)) := none
  /-- `--races`, `--race-rule`: the fields they add, rendered last. -/
  extra : List (String × JVal) := []

/-- The record's outcome. -/
def Record.outcome (r : Record) : OutcomeJ :=
  [("verdict", .str r.verdict), ("value", r.value), ("stdout", .str r.stdout),
   ("ub_message", optStr r.ubMessage)]

def Record.render (r : Record) : String :=
  let count (f : Choices → Nat) : JVal := match r.choices with
    | some c => .num (f c)
    | none => .null
  let sampled : List (String × JVal) := match r.outcomes with
    | some os =>
      [("outcomes", .arr (os.map fun (o, ms) => .obj (o ++ [("modes", .arr (ms.map .str))]))),
       ("outcomes_complete", .bool false)]
    | none => []
  JVal.render <| .obj <|
    [("file", .str r.file), ("mode", .str r.mode)] ++ r.outcome ++ r.io.fields ++
    [("detail", optStr r.detail), ("stage", .str r.stage.name),
     ("internal_choices", count (·.value)), ("alloc_choices", count (·.alloc)),
     ("layout_choices", count (·.layout))] ++ sampled ++ r.extra

/-- The distinct outcomes of `rs`, in order of first appearance, each with the modes of the records
that have it. -/
def group (rs : List Record) : List (OutcomeJ × List String) :=
  let keyed := rs.foldl (init := ([] : List (String × OutcomeJ × List String))) fun acc r =>
    let key := (JVal.obj r.outcome).render
    if acc.any (·.1 == key) then
      acc.map fun (k, o, ms) => if k == key then (k, o, ms ++ [r.mode]) else (k, o, ms)
    else acc ++ [(key, r.outcome, [r.mode])]
  keyed.map (·.2)

/-! ## Running `main` -/

/-- The value of `main`'s result as llubi's exit status (`llubi.cpp`): for an integer return type,
the low 8 bits, or `"poison"`; `0` for `void` and any other type. -/
def retValue (t : Ty) (v : Val) : JVal :=
  match t, v with
  | .int _, .int _ (.val x) => .num (x.toNat % 256)
  | .int _, .int _ .poison => .str "poison"
  | _, _ => .num 0

/-- The record of a finished run of `main` (return type `t`) that wrote `out`. -/
def endRecord (file : String) (t : Ty) (out : String) : MEnd → Record
  | (.ok (.ret v), _) => { file, verdict := "ret", value := retValue t v, stdout := out }
  | (.ok (.unwind _), _) =>
    { file, verdict := "ret", value := .str "abort", stdout := out,
      detail := some "exception unwinding out of main (std::terminate)" }
  | (.error e, _) =>
    match e with
    | .ub why => { file, verdict := "ub", stdout := out, ubMessage := some why }
    | .unsupported what => { file, verdict := "unsupported", stdout := out, detail := some what }
    | .illFormed what =>
      { file, verdict := "crash", stdout := out, detail := some s!"ill-formed: {what}" }
    -- Raised by `Mem.alloc` when no address is admissible: a resource limit, as llubi's.
    | .oom => { file, verdict := "timeout", stdout := out, detail := some "out of memory" }
    | .stackOverflow =>
      { file, verdict := "timeout", stdout := out, detail := some "stack budget exceeded" }
    | .exit c => { file, verdict := "ret", value := .num (c.toNat % 256), stdout := out }
    | .trap => { file, verdict := "ret", value := .str "abort", stdout := out }
    -- A run a named assumption about the environment excludes (`Outcome.cut`): not a run.
    | .cut why => { file, verdict := "cut", stdout := out, detail := some why }

/-- **The interpreter's start state**, llubi's (`llubi.cpp`): `argc = 1`, `argv = {"FILE", NULL}`,
and an empty environment. The start function of the linked module `lm` reads it as its first
environment answers (`Start.answers`), the mode's own answers following unchanged (`withStart`). -/
def startAnswers (file : String) (lm : Module) : List Nat := Start.answers lm [file] []

/-- **The internal positions of the link's own placements** in a run of `lm`, the start link of
`m` (`Start.link`). Each placement reads one internal answer, in `initModule`'s order: the globals,
the definitions, the declarations, then each definition's label blocks. The link's are the reads
of its globals (after `m`'s), of the start function's code block (the last definition), of the
start built-ins' code blocks (after `m`'s declarations) and of the start function's label block
(the last ones), then those of `envp`'s two blocks in the start function (`Libc.startVec`), after
`argv`'s. `argv`'s two placements are not the link's: before the link, the interpreter placed
llubi's `argv` from the mode's answers too. -/
def startDraws (m lm : Module) : List Nat :=
  let g := lm.globals.size
  let f := lm.funcs.size
  let d := lm.decls.size
  let init := g + f + d + (lm.funcs.toList.map Func.addrCount).sum
  let labels := (lm.funcs.back?.map Func.addrCount).getD 0
  let ops := lm.decls.toList.filterMap fun dc => Libc.StartFn.ofName? dc.name
  let argv := if ops.contains .argv then 2 else 0
  List.range' m.globals.size (g - m.globals.size) ++ [g + f - 1] ++
    List.range' (g + f + m.decls.size) (d - m.decls.size) ++ List.range' (init - labels) labels ++
    (if ops.contains .envp then [init + argv, init + argv + 1] else [])

/-- **The start state of a run**: the environment answers the start function reads first
(`startAnswers`), after `skip` of the mode's, those `initModule` reads for the declarations'
contents (`Module.declaredBytes`), and the internal positions of the link's own placements
(`startDraws`). -/
structure StartState where
  env : List Nat := []
  skip : Nat := 0
  own : List Nat := []

/-- **The internal oracle `o` past the positions `own`**: a position of `own` answers `0`, as under
`det`, and any other one `o`'s answer at its index among the positions outside `own`. -/
def skipOwn (own : List Nat) (o : Oracle) : Oracle := fun i =>
  if own.contains i then 0 else o (i - (own.filter (· < i)).length)

/-- **The oracle `o` with the start state `st` read first**: environment answer `i` is `o`'s for
`i < st.skip` (the declarations' contents, which `initModule` reads before the start function
runs), then `st.env`'s, then `o`'s answer `i - st.env.length`; the link's own placements answer
`0` and read none of `o`'s internal answers (`skipOwn`). So the mode's answers reach the program's
own steps, environment and internal, at the positions they would without the start link, and a
seeded run makes the choices it made before the link. -/
def withStart (st : StartState) (o : Orc) : Orc :=
  { int := skipOwn st.own o.int,
    env := fun i =>
      if i < st.skip then o.env i
      else if i - st.skip < st.env.length then st.env.getD (i - st.skip) 0
      else o.env (i - st.env.length) }

/-- `withStart` on the main thread's oracle of a pool oracle, which runs the start function. -/
def withStartP (st : StartState) (po : Concurrency.POrc) : Concurrency.POrc :=
  { po with thr := fun t => if t = Concurrency.Tid.root then withStart st (po.thr t) else po.thr t }

/-- The continuation-byte ranges of a well-formed UTF-8 sequence led by `b`, or `none` if `b`
cannot lead one (Unicode §3.9, Table 3-7). -/
def utf8Tail (b : UInt8) : Option (List (UInt8 × UInt8)) :=
  let c : UInt8 × UInt8 := (0x80, 0xBF)
  if b < 0x80 then some []
  else if b < 0xC2 then none
  else if b < 0xE0 then some [c]
  else if b = 0xE0 then some [(0xA0, 0xBF), c]
  else if b = 0xED then some [(0x80, 0x9F), c]
  else if b < 0xF0 then some [c, c]
  else if b = 0xF0 then some [(0x90, 0xBF), c, c]
  else if b < 0xF4 then some [c, c, c]
  else if b = 0xF4 then some [(0x80, 0x8F), c, c]
  else none

/-- How many leading bytes of `bs` fall in the successive ranges `rs`. -/
def utf8Match : List (UInt8 × UInt8) → List UInt8 → Nat
  | (lo, hi) :: rs, b :: bs => if lo ≤ b && b ≤ hi then utf8Match rs bs + 1 else 0
  | _, _ => 0

/-- Standard output as llubi's oracle reads it (`bytes.decode("utf-8", errors="replace")`): UTF-8,
each maximal ill-formed subpart replaced by one U+FFFD, the valid sequences kept. -/
def decodeOut (bs : ByteArray) : String :=
  match String.fromUTF8? bs with
  | some s => s
  | none => go (bs.size + 1) bs.toList ""
where
  go : Nat → List UInt8 → String → String
    | 0, _, acc | _, [], acc => acc
    | n + 1, b :: rest, acc =>
      match utf8Tail b with
      | none => go n rest (acc.push '\uFFFD')
      | some tail =>
        let k := utf8Match tail rest
        let s := if k = tail.length then
            (String.fromUTF8? (ByteArray.mk (b :: rest.take k).toArray)).getD "\uFFFD"
          else "\uFFFD"
        go n (rest.drop k) (acc ++ s)

/-- **A run's output beyond standard output, and its input** (module docstring, *Output and
input*), from its trace `evs`, each decoded as standard output is (`decodeOut`). -/
def ioOf (evs : Array Event) : Io :=
  let (os, is) := Exec.descriptors evs
  { stderr := decodeOut (Exec.output 2 evs)
    outputs := (os.filter fun d => d != 1 && d != 2).map fun d => (d, decodeOut (Exec.output d evs))
    inputs := is.map fun d => (d, decodeOut (Exec.input d evs))
    signal := match evs.back? with | some (.signaled n) => some n | _ => none }

/-- The events of a halted run. -/
def haltEvents {X Y : Type} : FVM.Exec.Halt Event X Y → Array Event
  | .done evs _ => evs
  | .outOfFuel evs _ => evs
  | .stuck evs => evs

/-- Per-file llubi flags (`; ORACLE-ARGS:` lines, `scripts/difftest/README.md`), as `oracle.py`
reads them: the first 4096 bytes decoded lossily, each matching line split on all whitespace. -/
def oracleArgs (src : ByteArray) : List String :=
  (decodeOut (src.extract 0 4096)).splitOn "\n" |>.filterMap (·.dropPrefix? "; ORACLE-ARGS:")
    |>.flatMap fun l => (l.toString.split Char.isWhitespace).toList.map (·.toString)
      |>.filter (· ≠ "")

/-- What a run of ours takes from the command line and the file's flags. -/
structure Opts where
  /-- Machine steps before a `timeout` (llubi `--max-steps`). -/
  fuel : Nat
  /-- The interpreter-only heap cap in bytes (`--max-mem N`, or llubi's `--max-mem=N` in the file's
  flags, which also counts the stack and globals there; a stack overrun under llubi is a llubi
  `timeout`, inconclusive against any verdict of ours). None by default: no cap, and no sum of the
  live heap blocks at each allocation. -/
  heapLimit : Option Nat := none
  /-- The interpreter-only bulk cap (`SemCfg.bulkLimit`). -/
  bulkLimit : Option Nat := some (4 * 2 ^ 20)
  /-- The floating-point configuration (`SemCfg.fp`): `--nan-default`, `--fp-reads`. -/
  fp : FpCfg := {}
  /-- The exact `noalias` check (`SemCfg.exact`): on in the default run (module docstring, *The
  default run: exact*), off in the relaxed one (`--relaxed`, `runFile`). -/
  exact : Bool := false
  /-- The opt-in target fact `ctype-signed-char` (`SemCfg.ctypeSignedChar`, `--ctype-signed-char`):
  glibc's extent of the `<ctype.h>` tables, `[-128, 255]`. Off by default. -/
  ctypeSignedChar : Bool := false
  /-- The start's answers of `--os-config` (`SemCfg.osStart`, module docstring, *The OS start*);
  `none` by default, where the first system call draws them. -/
  osStart : Option (List Nat) := none
  /-- Where the OS entries' answers come from (`SemCfg.osSource`, `--stdin`, `--os-replay`); the
  environment oracle by default. -/
  osSource : OsSource := .oracle

/-- The configuration of a run: the reference stack configuration plus the interpreter-only
caps, the floating-point configuration of the command line, the opt-in target fact
`ctype-signed-char`, the `noalias` check of `o.exact` (`SemCfg.exact`'s one field when on), and the
configured OS start and source of answers. -/
def Opts.cfg (o : Opts) : SemCfg :=
  { heapLimit := o.heapLimit, bulkLimit := o.bulkLimit, fp := o.fp, noaliasExact := o.exact,
    ctypeSignedChar := o.ctypeSignedChar, osStart := o.osStart, osSource := o.osSource }

/-- `--max-steps=0`: llubi's "no limit". -/
def unlimitedFuel : Nat := 2 ^ 64

/-- Apply one per-file llubi flag, matched by its exact name, or say why the run would not be
faithful. Without effect on a run of ours: `--deterministic`/`--seed` (the mode decides,
`oracle.py` drops them), the undef and NaN choices (overridden by `--deterministic`),
representation-only flags, and `--max-stack-depth` (only ever a llubi `timeout`). Any other flag
is not modelled: `unsupported`, never a silent run. -/
def Opts.apply (o : Opts) (a : String) : Except String Opts :=
  let (name, val) := match a.splitOn "=" with
    | [n] => (n, none)
    | n :: rest => (n, some ("=".intercalate rest))
    | [] => ("", none)
  let num (k : Nat → Opts) : Except String Opts :=
    match val.bind (·.toNat?) with
    | some n => .ok (k n)
    | none => .error s!"ORACLE-ARGS {a}: not a number"
  match name, val with
  | "--deterministic", none | "--disable-verify", none
  | "--use-constant-int-for-fixed-length-splat", none => .ok o
  | "--seed", some _ | "--undef-behavior", some _ | "--nan-behavior", some _
  | "--max-stack-depth", some _ => .ok o
  | "--max-steps", some _ => num fun n => { o with fuel := if n = 0 then unlimitedFuel else n }
  | "--max-mem", some _ => num fun n => { o with heapLimit := some n }
  | _, _ => .error s!"ORACLE-ARGS {a} not honoured"

/-- Machine steps of the `mustprogress` detector after a timeout (`Exec.mpAfter`). Brent's search
finds a silent cycle of length `λ` entered after `μ` steps within about `μ + 2λ` steps; each step
compares two configurations, memory included, so the bound stays small. -/
def mpFuel : Nat := 2 ^ 16

/-- **The readings may differ on a silent cycle of the module**: it has a step that counts as
progress under some reading (`IR.Module.hasProgSteps`: an atomic access or a fence, or a call of a
built-in that may synchronise without `allockind`, `IR.Decl.countsAs`), or a loop
whose latches disagree on its loop identifier (`IR.Module.mpOpen`). Without either, every reading
sees the same cycles, `Exec.mpAfterU` finds what `Exec.mpAfter` finds (`mpAfterU_eq_mpAfter`), and
the runs skip its search after a miss of `Exec.mpAfter` (a second Brent search of up to `mpFuel`
steps on every `timeout`). -/
def mpReadingsMayDiffer (m : Module) : Bool := m.hasProgSteps || !m.mpOpen.isEmpty

/-- Without a step that counts under one reading only and without an open loop, the detector at
the reading with more UB is the detector at `.transitive`. -/
theorem detectProgressAt_literal_eq [Who] {cfg : SemCfg} {m : Module} {o : Orc} {x : MCfg}
    {fuel : Nat} (hg : mpReadingsMayDiffer m = false) :
    detectProgressAt .direct cfg m o x fuel = detectProgress cfg m o x fuel := by
  simp only [mpReadingsMayDiffer, Bool.or_eq_false_iff, Bool.not_eq_false', List.isEmpty_iff]
    at hg
  obtain ⟨hp, ho⟩ := hg
  have hprog : progAt .direct m = progAt .transitive m := by
    funext x; rw [progAt_eq_false hp, progAt_eq_false hp]
  have hopen (f : FnId) : m.openHeaders f = [] := by
    simp [Module.openHeaders, ho]
  have hloop : inLoopFrameR .direct m = inLoopFrameR .transitive m := by
    funext f h k z
    have hol : m.openLoop f h = [] := by
      unfold Module.openLoop; split <;> simp [hopen]
    have hin : inLoopFrame f [] k z = false := by
      unfold inLoopFrame; split <;> simp
    simp [inLoopFrameR, hol, hin]
  simp only [detectProgress, detectProgressAt, loopCycleOK, hprog, hopen, hloop]
  rfl

/-- **The guard changes no verdict**: where the readings cannot differ, `Exec.mpAfterU` is
`Exec.mpAfter`, so after a miss of `Exec.mpAfter` it misses too. -/
theorem mpAfterU_eq_mpAfter {cfg : SemCfg} {m : Module} {o : Orc} {fuel : Nat}
    {h : FVM.Exec.Halt Event MCfg MEnd} (hg : mpReadingsMayDiffer m = false) :
    Exec.mpAfterU cfg m o fuel h = Exec.mpAfter cfg m o fuel h := by
  cases h with
  | outOfFuel evs x => exact @detectProgressAt_literal_eq Who.main cfg m o x fuel hg
  | _ => rfl

/-- **The search for a cycle the readings do not decide**, after `Exec.mpAfter` missed:
`Exec.mpAfterU` where the readings may differ (`mpReadingsMayDiffer`), none elsewhere
(`mpAfterU_eq_mpAfter`). -/
def mpUndecided (cfg : SemCfg) (m : Module) (o : Orc) (h : FVM.Exec.Halt Event MCfg MEnd) :
    Option (Nat × Nat) :=
  if mpReadingsMayDiffer m then Exec.mpAfterU cfg m o mpFuel h else none

/-- After a miss of `Exec.mpAfter`, the guarded search is `Exec.mpAfterU`'s. -/
theorem mpUndecided_eq {cfg : SemCfg} {m : Module} {o : Orc}
    {h : FVM.Exec.Halt Event MCfg MEnd} (hmiss : Exec.mpAfter cfg m o mpFuel h = none) :
    mpUndecided cfg m o h = Exec.mpAfterU cfg m o mpFuel h := by
  unfold mpUndecided
  cases hg : mpReadingsMayDiffer m
  · rw [mpAfterU_eq_mpAfter hg, hmiss]; rfl
  · rfl

/-! ## Counting the internal choices -/

/-- The step from `x` belongs to an environment frame: setting it up, running it, or resuming it.
Its internal choices are the built-ins' (`IR/Sem/Libc.lean`, `IR/Sem/Eh.lean`): the success of an
allocation and the new block's address. -/
def envStep : MCfg → Bool
  | (.call c _, _) => (c.code matches .decl _)
  | (.exec (.env _) _, _) => true
  | (.ret _ (.env _ :: _), _) => true
  | _ => false

/-- The tap of a run (`Exec.run`). It sees each configuration before its step, so the positions a
step read are known at the next configuration, or at the last state: `[t₀, t₁)`, for the internal
counter `t₀` before the step and `t₁` after. It counts the reads and placements of environment
steps (`choices`). -/
structure Tally where
  envReads : Nat := 0
  envPlaced : Nat := 0
  /-- The step under way: whether it is an environment step, and the internal counter and the
  number of blocks before it. The set-up, which runs before the first configuration, places the
  module's blocks outside any environment frame. -/
  pending : Option (Bool × Nat × Nat) := some (false, 0, St.init.mem.blocks.size)

/-- Account for the step under way, if any, which ended in a state whose internal counter is `t₁`
and whose memory has `b₁` blocks. -/
def Tally.closeAt (t : Tally) (t₁ b₁ : Nat) : Tally :=
  match t with
  | { envReads, envPlaced, pending } =>
  match pending with
  | none => t
  | some (env, t₀, b₀) =>
    { envReads := if env then envReads + (t₁ - t₀) else envReads
      envPlaced := if env then envPlaced + (b₁ - b₀) else envPlaced
      pending := none }

/-- Account for the step under way, if any, which ended in state `s`. -/
def Tally.close (t : Tally) (s : St) : Tally :=
  t.closeAt s.ticks.int s.mem.blocks.size

/-- What the tap reads of a configuration: whether its step is an environment step, the internal
counter and the number of blocks. -/
def Tally.summary (x : MCfg) : Bool × Nat × Nat :=
  (envStep x, x.2.ticks.int, x.2.mem.blocks.size)

/-- The tap on the summary `p` of a configuration (`Tally.summary`): close the step before it, and
open the configuration's step. -/
def Tally.tapP (t : Tally) (p : Bool × Nat × Nat) (_ : List Event) : Tally :=
  { t.closeAt p.2.1 p.2.2 with pending := some p }

/-- The tap of a run, on the whole configuration. -/
def Tally.tap (t : Tally) (x : MCfg) (l : List Event) : Tally :=
  t.tapP (Tally.summary x) l

/-- The tap reads a configuration through its summary only. -/
theorem Tally.tap_eq_tapP : Tally.tap = fun t x l => Tally.tapP t (Tally.summary x) l := rfl

/-- The choice counts of a run whose last state is `s`, from its closed tally. Every read that
places no block, in the set-up or in a step outside environment frames, is a value choice. -/
def Tally.choices (t : Tally) (s : St) : Choices :=
  let layout := s.mem.blocks.size - St.init.mem.blocks.size
  let alloc := t.envReads - t.envPlaced
  { value := s.ticks.int - layout - alloc, alloc, layout }

/-! ## The run with the tap's summary taken before each step

`Exec.run` applies its tap to each configuration after the configuration's step (`Exec.loop`), so
compiled code would keep the configuration, with its state and memory, alive during the step, and
the step's writes would copy what they update. `Tally.tap` reads three numbers of a configuration
(`Tally.summary`); `runP` runs the Core's `Exec.loop`, which takes them before the step, so the
step holds the only reference to the configuration. `run_eq_runP`: it is `Exec.run`. -/

/-- `Exec.run` over `Exec.loop`: the tap `tap` reads the summary `π x` of each configuration `x`,
taken before the configuration's step. -/
def runP {O P : Type} (cfg : SemCfg) (m : Module) (setup : M CallTarget) (o : Orc)
    (π : MCfg → P) (tap : O → P → List Event → O) (fuel : Nat) (o₀ : O) :
    FVM.Exec.Halt Event MCfg MEnd × O :=
  match setup.run o St.init with
  | .ret l (.ok c, s) =>
    FVM.Exec.loop (machineT cfg m o) π tap fuel l.toArray o₀ (.call c rootStack, s)
  | .ret l (.error e, s) => (.done l.toArray (.error e, s), o₀)
  | .div _ => (.stuck #[], o₀)

/-- FVM's loop with the summary `id` and an observer that reads `π x` is the loop with the summary
`π`. -/
theorem exec_loop_id_eq_loop {X Y E O P : Type} (step : X → FVM.T E (X ⊕ Y)) (π : X → P)
    (tap : O → P → List E → O) :
    ∀ (n : Nat) (acc : Array E) (o : O) (x : X),
      FVM.Exec.loop step id (fun o x l => tap o (π x) l) n acc o x = FVM.Exec.loop step π tap n acc o x
  | 0, _, _, _ => rfl
  | n + 1, acc, o, x => by
    simp only [FVM.Exec.loop]
    cases step x with
    | div => rfl
    | ret l r =>
      cases r with
      | inl x' => exact exec_loop_id_eq_loop step π tap n _ _ x'
      | inr y => rfl

/-- **`runP` is `Exec.run`** with the tap reading the summary, so a finished `runP` is the
reference run (`Exec.run_done`). -/
theorem run_eq_runP {O P : Type} (cfg : SemCfg) (m : Module) (setup : M CallTarget) (o : Orc)
    (π : MCfg → P) (tap : O → P → List Event → O) (fuel : Nat) (o₀ : O) :
    Exec.run cfg m setup o (fun t x l => tap t (π x) l) fuel o₀ =
      runP cfg m setup o π tap fuel o₀ := by
  unfold Exec.run FVM.Exec.runCall runP
  cases setup.run o St.init with
  | div => rfl
  | ret l p =>
    obtain ⟨r, s⟩ := p
    cases r with
    | ok c => exact exec_loop_id_eq_loop (machineT cfg m o) π tap fuel _ _ _
    | error => rfl

/-! ## Running a module -/

/-- A module that the front end and the checker accepted, with its run's set-up. -/
structure Prepared where
  file : String
  m : Module
  opts : Opts
  /-- The return type of `main`. -/
  ret : Ty
  setup : M CallTarget
  /-- The same set-up over the poisoning heap (`--races`, `--race-rule`): the same requests, in the
  same order, so the same blocks at the zero oracle. -/
  setupL : MG PMem CallTarget
  /-- The same set-up over the registry (`threadsInitR`), for a threaded module: its requests reach
  the registry, which records the kept globals' blocks from `initModule`'s allocations
  (`WithReg.noteKept`, `Module.locKept`). -/
  setupR : MG RMem CallTarget
  /-- The same set-up over the poisoning heap with the registry (`pThreadsInitR`), as `setupR`. -/
  setupRL : MG RPMem CallTarget
  /-- The module's alias table, checked against it (`AATable.check`): the default run judges it;
  empty in the relaxed run, which drops the alias metadata (`prepare`). -/
  table : AATable := {}
  /-- The start state: its environment answers, read before the mode's, and the link's own
  placements, which read none of the mode's answers (`StartState`, `withStart`). -/
  start : StartState := {}

/-- The set-up of a run of `f` of `m` with arguments `args`: initialise the module, then call
`f`, as the main thread (`Who.main`). The interpreter runs the start function of the linked module
(`Start.startFn`), with no argument. -/
def mainSetup {H : Type} [LHeap H] (m : Module) (f : FnId) (args : MG H (List Val)) :
    MG H CallTarget :=
  haveI : Who := Who.main
  do
    initModule m
    return { code := .fn f, args := ← args }

/-- **The pipeline up to the machine**, or the `unsupported` record of the stage that rejected the
file (module docstring, *The pipeline*). With `exact`, the default run's (module docstring, *The
default run: exact*): the module with its alias table (`Elab.elabModuleAA`), the table checked
against the module after `Module.wf` (`AATable.check`, stage `wf`), and the exact configuration
(`Opts.exact`). Without, the relaxed run's: the module alone (`elaborateWith`, which drops the alias
metadata), the empty table, and the relaxed configuration. `signedChar` is the opt-in target fact
`ctype-signed-char` (`Opts.ctypeSignedChar`), which the start link reads too: the ctype tables'
extent. -/
def prepare (fuel : Nat) (file : String) (src : ByteArray) (eo : Elab.Options := {})
    (fp : FpCfg := {}) (heapLimit : Option Nat := none) (exact : Bool := false)
    (signedChar : Bool := false) (osStart : Option (List Nat) := none)
    (osSource : OsSource := .oracle) : Except Record Prepared := do
  let reject (stage : Stage) (what : String) : Record :=
    { file, verdict := "unsupported", detail := some what, stage }
  let raw ← (parseModuleBytes src).mapError fun e => reject .parse s!"parse: {e}"
  let front : Except String (Module × AATable) :=
    if exact then Elab.elabModuleAA raw eo else (·, {}) <$> elaborateWith eo raw
  let (m, table) ← front.mapError fun e => reject .elab s!"elaborate: {e}"
  m.wf.mapError fun e => reject .wf s!"wf: {e}"
  if exact then (table.check m).mapError fun e => reject .wf s!"wf: {e}"
  let opts ← ((oracleArgs src).foldlM Opts.apply
    { fuel, fp, heapLimit, exact, ctypeSignedChar := signedChar, osStart, osSource }).mapError
    (reject .run)
  let some f := m.funcs.findIdx? (·.name == "main") | throw (reject .run "no function main")
  let fn := m.funcs[f]!
  let lm ← (Start.link m opts.ctypeSignedChar).mapError fun e =>
    reject .run s!"the start link: {e}"
  return { file, m := lm, opts, ret := fn.ty.ret, setup := mainSetup lm (Start.startFn lm) (pure []),
           setupL := mainSetup lm (Start.startFn lm) (pure []),
           setupR := mainSetup lm (Start.startFn lm) (pure []),
           setupRL := mainSetup lm (Start.startFn lm) (pure []), table,
           start := { env := startAnswers file lm, skip := lm.declaredBytes,
                      own := startDraws m lm } }

/-- How a run went. -/
structure Ran where
  record : Record
  /-- The closed tally; `none` if a step diverged. -/
  tally : Option Tally
  /-- The run exhausted its fuel. -/
  outOfFuel : Bool

/-- **The run at oracle `o`** (`Exec.run` with the tap `Tally.tap`, run as `runP`, `run_eq_runP` and
`Tally.tap_eq_tapP`; so a finished one is the reference run at `o`, `Exec.run_done`), recorded
with `mode`, the tally starting as `t₀`. On a timeout, the `mustprogress` detector searches from
the last configuration, at `o`. -/
def Prepared.run (p : Prepared) (o : Orc) (mode : String) (t₀ : Tally := {}) : Ran :=
  let o := withStart p.start o
  let file := p.file
  let out (evs : Array Event) := decodeOut (Exec.stdout evs)
  let jumps := p.m.usesJumps
  let (h, t) := if jumps then
      let (h, t) := Sjlj.runPJ p.opts.cfg p.m p.setup o (Tally.summary ∘ Sjlj.cfgProj) Tally.tapP
        p.opts.fuel t₀
      (Sjlj.haltOf h, t)
    else runP p.opts.cfg p.m p.setup o Tally.summary Tally.tapP p.opts.fuel t₀
  let (r, last) : Record × Option St := match h with
    | .done evs y => (endRecord file p.ret (out evs) y, some y.2)
    | .outOfFuel evs x =>
      let r : Record := match if jumps then none else Exec.mpAfter p.opts.cfg p.m o mpFuel h with
        | some (lead, len) =>
          { file, verdict := "ub", stdout := out evs,
            ubMessage := some "mustprogress: a silent cycle in a mustprogress activation",
            detail := some s!"fuel ({p.opts.fuel} steps) exhausted; silent cycle of {len} steps after {lead} more" }
        | none =>
          match if jumps then none else mpUndecided p.opts.cfg p.m o h with
          | some (lead, len) =>
            { file, verdict := "unsupported", stdout := out evs,
              detail := some s!"mustprogress: a silent cycle of {len} steps after {lead} more that \
                the readings do not decide (its only steps that may count as progress are atomic \
                accesses or fences not every reading counts, or it stays in a loop whose latches \
                disagree on its loop identifier); fuel ({p.opts.fuel} steps) exhausted" }
          | none =>
            { file, verdict := "timeout", stdout := out evs,
              detail := some s!"fuel ({p.opts.fuel} steps) exhausted" }
      (r, some x.2)
    | .stuck evs =>
      ({ file, verdict := "crash", stdout := out evs, detail := some "a machine step diverged" }, none)
  let t := last.map t.close
  { record := { r with mode, choices := do (← t).choices (← last), io := ioOf (haltEvents h) },
    tally := t, outOfFuel := h matches .outOfFuel .. }

/-! ## Seeded oracles -/

/-- splitmix64's increment, `⌊2⁶⁴/φ⌋` (odd). -/
def golden : UInt64 := 0x9E3779B97F4A7C15

/-- splitmix64's output function (Steele, Lea and Flood, OOPSLA 2014; Java's
`SplittableRandom.mix64`): a bijection of `UInt64` with good avalanche, so consecutive seeds and
positions give unrelated answers. -/
def mix64 (z : UInt64) : UInt64 :=
  let z := (z ^^^ (z >>> 30)) * 0xBF58476D1CE4E5B9
  let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
  z ^^^ (z >>> 31)

/-- The pseudo-random answers of seed `n`: position `i` gets the `(i+1)`-th output of splitmix64
started in state `n`, a full 64-bit value (a `freeze` keeps its low bits, a placement uses it as an
address when admissible). -/
def seedAnswers (n : Nat) : Oracle :=
  fun i => (mix64 (UInt64.ofNat n + (UInt64.ofNat i + 1) * golden)).toNat

/-- The environment answers of seed `n` (`--env-seed`): at about one position in eight, a
pseudo-random answer below `1024`, else zero (keep the byte, free nothing, return). Sparse, so
that a run gets past its first external call; small, so that a byte answer is a data byte or a
poison one, and the action answer (`EnvAct.ofAnswer`, `k % 6`) any action. -/
def envSeedAnswers (n : Nat) : Oracle := fun i =>
  let z := mix64 (UInt64.ofNat n * golden + (UInt64.ofNat i + 1) * 0xD1B54A32D192ED03)
  if z % 8 == 0 then ((z >>> 8) % 1024).toNat else 0

/-- `--fail-seed`'s default rate: one position in `16` answers `1`. -/
def failRate : Nat := 16

/-- The internal answers of fail seed `n` at rate `k` (`--fail-seed`, module docstring): `1` at
about one position in `k`, pseudo-randomly, `0` elsewhere. Answer `1` is the failure of every
allocation and thread creation (`Libc.allocSucceeds`, `Eh.allocate`, `threadCall`) and the
exceptional branch of the other two-valued choices; answer `0` is `det`'s, so a run fails where
the fail seed says and otherwise follows `det`'s choices. A rate of `1` answers `1` everywhere. -/
def failAnswers (k n : Nat) : Oracle := fun i =>
  let z := mix64 (UInt64.ofNat n * 0xD1B54A32D192ED03 + (UInt64.ofNat i + 1) * golden)
  if z.toNat % k == 0 then 1 else 0

/-- The internal answers of layout seed `n` (`--layout-seed`, module docstring): at each position,
the top bit of a hash picks either seed `n`'s answer or an address-like one, `4 * (1 + z mod
(2^44 - 1))`: nonzero, a multiple of 4 and below `2^46`, so that `Mem.place` takes it as the
address of any block aligned to 4 or less (and to 8 or 16 with probability `1/2`, `1/4`) that it
does not overlap. Such answers are never `1`, so allocations still succeed. -/
def layoutAnswers (n : Nat) : Oracle := fun i =>
  let z := mix64 (UInt64.ofNat n * 0x94D049BB133111EB + (UInt64.ofNat i + 1) * golden)
  if z >>> 63 == 0 then seedAnswers n i else 4 * (1 + (z % 0xFFFFFFFFFFF).toNat)

/-- The fixed oracle of seed `n` (`--oracle-seed`): `seedAnswers n` inside, zero to the
environment, as in `det`. -/
def seedOrc (n : Nat) : Orc := { Orc.zero with int := seedAnswers n }

/-- `Orc.ofList` over arrays: each answer is read in constant time, where `List.getD` walks the
list, so a replay of `n` answers (`--oracle-list`, `--env-list`) takes time linear in `n`. -/
def orcOfLists (int env : List Nat) : Orc :=
  let a := int.toArray
  let b := env.toArray
  ⟨fun i => a[i]?.getD 0, fun i => b[i]?.getD 0⟩

/-- Compiled code runs `orcOfLists` for `Orc.ofList` (in this module, after this point, and in
the modules that import it); proofs keep `Orc.ofList`. -/
@[csimp] theorem ofList_eq_orcOfLists : @Orc.ofList = @orcOfLists := by
  funext int env
  simp only [Orc.ofList, orcOfLists, List.getElem?_toArray, List.getD_eq_getElem?_getD]

/-- **The run of seed `n`**: the run at the fixed oracle `seedOrc n` (module docstring, *The seeded
oracles*), so a finished one is the reference run at it (`Exec.run_done`). -/
def Prepared.runSeed (p : Prepared) (n : Nat) : Record :=
  (p.run (seedOrc n) s!"oseed:{n}").record

/-! ### Threads -/

/-- The seed of thread `t`'s answers in a seeded mode of seed `n`: `n` for the main thread, so
that a module whose main thread is its only one runs as under the sequential mode, and for every
other thread a hash of `n` and its id's code (`Tid.enc`, injective), so that two threads read
unrelated answers. -/
def threadSeed (n : Nat) : Concurrency.Tid → Nat
  | [] => n
  | k :: t =>
    let e := UInt64.ofNat (Concurrency.Tid.enc (k :: t))
    (mix64 (UInt64.ofNat n * golden + e * 0xBF58476D1CE4E5B9)).toNat

/-- **The pool oracle of a seeded mode** of seed `n` whose internal answers are `ans`: thread `t`
answers `ans (threadSeed n t)` inside and zero to the environment, the scheduler answers seed
`n`'s (`schedOf`, as `--sched-seed n`). -/
def porcSeeded (ans : Nat → Oracle) (n : Nat) : Concurrency.POrc :=
  { thr := fun t => { Orc.zero with int := ans (threadSeed n t) },
    sched := Concurrency.schedOf n }

/-- The main thread's oracle of a seeded pool oracle is the sequential seed's. -/
theorem porcSeeded_root (ans : Nat → Oracle) (n : Nat) :
    (porcSeeded ans n).thr Concurrency.Tid.root = { Orc.zero with int := ans n } := rfl

/-- The pool oracle of a replay (`--oracle-list`, `--env-list`) in a threaded module: the main
thread answers from the lists (`Orc.ofList`), every other thread zero, the scheduler as `det`. -/
def porcList (int env : List Nat) : Concurrency.POrc :=
  { thr := fun t => if t = Concurrency.Tid.root then Orc.ofList int env else Orc.zero,
    sched := Concurrency.schedOf 0 }

/-! ## Threaded modules -/

/-- **The record of a barrier fault** of thread `i` at barrier `b` (`Fault.bar`), by its kind under
the pool kinds of a launch, the pool that creates barriers (`launchKinds`, as `launchProg` takes
them): `ub` for every reason, an exit-order breach at the strict barrier of `.aligned`
(`BarFail.exit`) included (docs: threads and GPU launches, "Barrier exit-order breaches"); a kind
other than `ub` would be `unsupported`. -/
def barRecord (file out : String) (i b : Concurrency.Tid) (why : Concurrency.BarFail) : Record :=
  let what := s!"barrier {b.enc}: thread {i.enc}'s operation failed ({repr why})"
  match launchKinds.bar why with
  | .ub => { file, verdict := "ub", stdout := out, ubMessage := some what }
  | _ => { file, verdict := "unsupported", stdout := out, detail := some what }

/-- The record of a finished pool run (module docstring, *Threaded modules*): a thread's outcome
as `endRecord` reads it, the thread named when it is not the main one; a join fault as `ub`; a
barrier fault by its kind (`barRecord`); a stop with the main thread not finished as a `deadlock`
`timeout`. -/
def poolRecord {μ σ C : Type} (file : String) (t : Ty) (out : String) :
    Concurrency.Out σ μ Outcome Event C Ret → Record
  | (.error (i, .err e), _) =>
    let r := endRecord file t out (.error e, { mem := Mem.empty })
    if i = .root then r
    else { r with detail := some (s!"thread {i.enc}" ++ ((r.detail.map (": " ++ ·)).getD "")) }
  | (.error (i, .join u _), _) =>
    { file, verdict := "ub", stdout := out,
      ubMessage := some s!"pthread_join: thread {i.enc} joins thread {u.enc}, which is itself, does not exist, or has been joined already" }
  | (.error (i, .bar b why), _) => barRecord file out i b why
  | (.ok (), k) =>
    match (k.get .root).map (·.status) with
    | some (Concurrency.Status.done r) => endRecord file t out (.ok r, { mem := Mem.empty })
    | _ => { file, verdict := "timeout", stdout := out,
             detail := some "deadlock: every thread is finished or blocked, the main thread blocked" }

/-! ## Races (`--races`, `--race-rule`) -/

/-- What `--races` and `--race-rule` ask for (module docstring, *Races*). -/
structure RaceOpts where
  /-- `--races`: the data races of each schedule run. -/
  races : Bool := false
  /-- `--race-rule`: each schedule's run under LangRef's race rule. -/
  rule : Bool := false
  /-- `--race-rule-rounds N`: at most `N` runs under the rule (`ruleFix`). -/
  rounds : Nat := 6
  /-- `--race-rule-extension N`: at most `N` pool steps after the first UB in each run under the
  rule (`ruleExtension`). -/
  extension : Nat := ruleExtension

/-- The record of a halted pool run (`poolRecord`; a `timeout` when the fuel ran out, `crash` when a
step diverged), with `mode`. -/
def haltRecord {Mv μ σ C X : Type} (file : String) (t : Ty) (mode : String) (fuel : Nat) :
    Exec.Halt (Concurrency.Ev Event Mv) X (Concurrency.Out σ μ Outcome Event C Ret) → Record
  | .done evs y =>
    { poolRecord file t (decodeOut (poolStdout evs)) y with mode, io := ioOf (poolTrace evs) }
  | .outOfFuel evs _ =>
    { file, mode, verdict := "timeout", stdout := decodeOut (poolStdout evs),
      io := ioOf (poolTrace evs), detail := some s!"fuel ({fuel} pool steps) exhausted" }
  | .stuck evs =>
    { file, mode, verdict := "crash", stdout := decodeOut (poolStdout evs),
      io := ioOf (poolTrace evs), detail := some "a thread step diverged" }

/-- **The pool run at pool oracle `po`** of a threaded module, recorded with `mode`
(`haltRecord`): over the registry of live rooted activations and of initialised synchronisation
objects in a threaded module (`runPoolRN`, `threadsInitR`, the setup over the registry,
`Prepared.setupR`; `ownFrames` as `Module.spawns`), so that `init; init` of one mutex is UB without
a second thread, and an
activation's `noalias`, `nofreeobj` and parameter `nofree` limits and its `captures` roots bind
every thread; over the whole memory otherwise (`runPoolN`: one thread, `runThreads_seq`). Both stop
at a wait nothing can end, the run's one thread waiting on a predicate that fails of the heap, as the
pool stops at a deadlock (`runPoolRNL`, `runPoolNL`, `loneWait`). A finished run is the pool's run at
`po` (`runPoolRN_done`, `runPoolN_done`), but for that stop, which reads a run that never ends. -/
def Prepared.runPool (p : Prepared) (po : Concurrency.POrc) (mode : String) : Ran :=
  let po := withStartP p.start po
  if p.m.threaded then
    ran (runPoolRNL p.opts.cfg p.m po p.opts.fuel
      (threadsInitR p.setupR p.m.spawns))
  else ran (runPoolNL p.opts.cfg p.m po p.opts.fuel (threadsInit p.setup))
where
  /-- A halted run's record, and whether its fuel ran out. -/
  ran {Mv X μ σ C : Type}
      (h : Exec.Halt (Concurrency.Ev Event Mv) X (Concurrency.Out σ μ Outcome Event C Ret)) : Ran :=
    { record := haltRecord p.file p.ret mode p.opts.fuel h, tally := none,
      outOfFuel := h matches .outOfFuel .. }

/-- The kind of a logged access. -/
def logKind : LogEv → String
  | .rd .. => "read"
  | .wr .. => "write"
  | .upd .. => "update"
  | .fence _ => "fence"
  | _ => "other"

/-- An ordering as LLVM IR spells it. -/
def ordName : AtomicOrd → String
  | .unordered => "unordered"
  | .monotonic => "monotonic"
  | .acquire => "acquire"
  | .release => "release"
  | .acqRel => "acq_rel"
  | .seqCst => "seq_cst"

/-- An access mode: `na` (not atomic), or its ordering and a scope other than `system`. -/
def modeName : AccMode → String
  | .na => "na"
  | .atom o .system => ordName o
  | .atom o .singleThread => ordName o ++ " syncscope(\"singlethread\")"
  | .atom o (.target s) => ordName o ++ s!" syncscope(\"{s}\")"

/-- The mode of a logged access. -/
def logMode : LogEv → Option AccMode
  | .rd m .. | .wr m .. | .upd m .. | .fence m => some m
  | _ => none

/-- The global variables' blocks in a run, with their names: the address tables of the threads
in the run's last configuration, the main thread's (or the launch's host's) first, then each
launched thread's, which holds its group's blocks of the per-group globals; a null entry (a
per-group global in the host's table, a built-in variable) names nothing. None when a step
diverged. -/
def globalBlocks {μ H C : Type} (m : Module) (h : PHaltG μ H C) : List (BlockId × String) :=
  let k? := match h with
    | .done _ (_, k) | .outOfFuel _ (_, k) => some k
    | .stuck _ => none
  match k? with
  | some k => k.thr.flatMap fun t =>
    (m.globals.toList.zip t.st.addrs.globals.toList).filterMap fun (g, p) =>
      if p.blk == Ptr.null.blk then none else some (p.blk, "@" ++ g.name)
  | none => []

/-- **A logged access as JSON**: its thread (`Tid.enc`, as in `detail`), kind, mode, location (the
global's name when the block is a global's, `object: null` otherwise), and, with `pos`, its
position in the run's log. -/
def accJ (names : List (BlockId × String)) (a : RAcc) (pos : Bool := true) : JVal :=
  let loc : List (String × JVal) := match a.lab.acc? with
    | some (x, _, _) =>
      [("object", match names.lookup x.blk with
          | some n => .str n
          | none => .null),
       ("block", .num x.blk), ("offset", .num x.off), ("size", .num x.size)]
    | none => []
  .obj <| [("thread", .num a.tid.enc), ("access", .str (logKind a.lab)),
    ("mode", .str (((logMode a.lab).map modeName).getD ""))] ++ loc ++
    (if pos then [("log_pos", .num a.pos)] else [])

/-- A race found, as reported: the two accesses of its first occurrence, how many pairs of
accesses of those threads, kinds, modes and locations raced, and in which schedules. -/
structure RaceE where
  /-- The two accesses without their positions, rendered: what makes two races the same. -/
  key : String
  /-- The earlier access of the first occurrence. -/
  first : JVal
  /-- The later one. -/
  second : JVal
  /-- The pairs of accesses so racing, over the schedules run. -/
  count : Nat
  /-- The schedules whose run had it. -/
  modes : List String

/-- The JSON of a race found. -/
def RaceE.json (e : RaceE) : JVal :=
  .obj [("first", e.first), ("second", e.second), ("occurrences", .num e.count),
        ("modes", .arr (e.modes.map .str))]

/-- Add the races `pairs` of the run of schedule `mode` to those found so far. -/
def addRaces (acc : List RaceE) (mode : String) (names : List (BlockId × String))
    (pairs : List (RAcc × RAcc)) : List RaceE :=
  pairs.foldl (init := acc) fun acc (a, b) =>
    let key := (accJ names a false).render ++ " | " ++ (accJ names b false).render
    if acc.any (·.key == key) then
      acc.map fun e => if e.key == key then
        { e with count := e.count + 1,
                 modes := if e.modes.contains mode then e.modes else e.modes ++ [mode] }
        else e
    else acc ++ [⟨key, accJ names a, accJ names b, 1, [mode]⟩]

/-- **The fields of `--races`** for runs over the logging heap, each with the record of the same
schedule's run, `r`, its run `h` and its record `l`: the pairs `rulePairs` finds in each run,
merged across the runs (`addRaces`), `races_complete: false`, and `races_detail` when a logging
run ended otherwise than its record's. -/
def racesFields {μ H C : Type} (m : Module) (runs : List (Record × PHaltG μ H C × Record)) :
    List (String × JVal) :=
  let es := runs.foldl (init := []) fun acc (r, h, _) =>
    addRaces acc r.mode (globalBlocks m h) (rulePairs (ruleAccs [] h.evs.toList))
  let off := runs.filterMap fun (r, _, l) =>
    if (JVal.obj l.outcome).render == (JVal.obj r.outcome).render then none
    else some s!"{r.mode}: {l.verdict} {((l.ubMessage <|> l.detail).getD "")}"
  [("races", .arr (es.map RaceE.json)), ("races_complete", .bool false)] ++
    (if off.isEmpty then [] else
      [("races_detail", .str s!"the logging run ended otherwise than the record's ({"; ".intercalate off}); its races are those of its log up to its end")])

/-- **The races of the runs at the pool oracles `ns`** (`--races`), each run over the poisoning
heap with no read poisoned, that is the logging heap, with the registry in a threaded module
(`pRunRWith`, as the record's `runPool`): the pairs `rulePairs` finds, by the race rule's
happens-before (`ruleAccs`), merged across the runs. Each run's end is checked against the record
of the same pool oracle, `ns`, which it must equal: the logging heap runs the content requests as
`Mem` does and judges `memory(...)`'s exemption as the record's heap does (the frames test from the
run's start, `LogHeap.ownFrames`, `WithReg.ownFrames`), except that it refuses an `unordered`
access in a module that spawns (`LogHeap.spawns`). -/
def Prepared.racesOf (p : Prepared) (ns : List (Concurrency.POrc × Record)) :
    List (String × JVal) :=
  let ns := ns.map fun (po, r) => (withStartP p.start po, r)
  if p.m.threaded then
    racesFields p.m <| ns.map fun (po, r) =>
      let h := pRunRWith p.opts.cfg p.m p.setupRL po p.opts.fuel []
      (r, h, haltRecord p.file p.ret r.mode p.opts.fuel h)
  else
    racesFields p.m <| ns.map fun (po, r) =>
      let h := pRunWith p.opts.cfg p.m p.setupL po p.opts.fuel []
      (r, h, haltRecord p.file p.ret r.mode p.opts.fuel h)

/-- **The record of a run under the rule** `rr` of `file`'s module `m`, of mode `mode`, its last
run recorded by `rec`, and the fields of `--race-rule` (`Prepared.ruleOf`). -/
def ruleFields {μ H C : Type} (file : String) (m : Module) (mode : String)
    (rec : PHaltG μ H C → Record) (rr : RuleResG μ H C) : Record × List (String × JVal) :=
  match rr.last with
  | none => ({ file, mode, verdict := "unsupported", detail := some "race rule: no run" }, [])
  | some (h, as) =>
    let names := globalBlocks m h
    let pick (ps : List Nat) : JVal :=
      .arr (ps.filterMap fun q => (as.find? (·.pos == q)).map (accJ names))
    let r := rec h
    let r := if rr.out.verdict == "nofixpoint" then
        { r with verdict := "unsupported", value := .null, ubMessage := none,
                 detail := some s!"race rule: no fixpoint in {rr.out.rounds} runs (the racing reads of the last run are not the reads it poisoned)" }
      else if rr.out.verdict == "readingsdiffer" then
        { r with verdict := "unsupported", value := .null, ubMessage := none,
                 detail := some ("race rule: the readings of what a faulting move keeps differ (" ++
                   ", ".intercalate (rr.out.readings.map fun (n, v) => n ++ ": " ++ v) ++ ")") }
      else if !rr.out.racyOther.isEmpty then
        { r with detail := some ("race rule: racing read-modify-writes are not poisoned, so a UB of their poison may be missed" ++ ((r.detail.map ("; " ++ ·)).getD "")) }
      else r
    (r, [("poisoned", pick rr.out.poison), ("racy_other", pick rr.out.racyOther),
         ("rounds", .num rr.out.rounds), ("fixpoint", .bool rr.out.fixed),
         ("silenced", .arr (rr.out.silenced.map fun t => .num t.enc)),
         ("extension_cut", .bool rr.out.extensionCut)] ++
       (if rr.out.readings.isEmpty then [] else
         [("readings", .arr (rr.out.readings.map fun (n, v) =>
           .obj [("reading", .str n), ("verdict", .str v)]))]))

/-- **The run at pool oracle `po` under the race rule** (`--race-rule`), as a record of mode `mode`,
and the fields that list its poisoned reads (`poisoned`), its racing read-modify-writes, not
poisoned (`racy_other`), the runs taken (`rounds`, at most `rounds`), whether the poisoned reads
are its racing reads (`fixpoint`), the threads silenced at their UB (`silenced`), and whether a run
was cut at `ext` steps after its first UB (`extension_cut`). In a threaded
module it runs over the registry (`ruleRunRWith`), as the record (`runPool`), so that the
registry's UB is its UB as it is the record's; otherwise over the poisoning heap alone
(`ruleRunWith`). No fixpoint within the rounds is `unsupported`; racing reads left unpoisoned are
named in `detail`, since their poison could make the run UB. Each run is a silent run of the pool
program over the poisoning heap from a start that holds its poisoned reads, a letter-first run of
that program when it finishes (`pRunRSilWith_done`, `pRunSilWith_done`); no theorem ties the
verdict to the LLVM bindings' model under the rule (`llvmPoison`, which judges the runs over the
guessing heap): it is a sample (`IR/Concurrency/Bind/RuleRun.lean`, *What a run is tied to*). -/
def Prepared.ruleOf (p : Prepared) (po : Concurrency.POrc) (mode : String) (rounds : Nat := 6)
    (ext : Nat := ruleExtension) : Record × List (String × JVal) :=
  let po := withStartP p.start po
  if p.m.threaded then
    ruleFields p.file p.m mode (haltRecord p.file p.ret mode p.opts.fuel)
      (ruleRunRWith p.opts.cfg p.m p.setupRL po p.opts.fuel rounds ext)
  else
    ruleFields p.file p.m mode (haltRecord p.file p.ret mode p.opts.fuel)
      (ruleRunWith p.opts.cfg p.m p.setupL po p.opts.fuel rounds ext)

/-- The JSON of a run under the rule: its mode and outcome, `detail`, and the rule's fields. -/
def ruleJ (r : Record × List (String × JVal)) : JVal :=
  .obj ([("mode", .str r.1.mode)] ++ r.1.outcome ++ [("detail", optStr r.1.detail)] ++ r.2)

/-- **The fields `--races` and `--race-rule` add** to the record of a threaded module whose runs at
the pool oracles `ns` ran, each with its record: `races`; `race_rule`, the first run's under the
rule; and with more than one run, `race_rule_outcomes`, the distinct outcomes under the rule, each
with its modes, as `outcomes`. -/
def Prepared.raceFields (p : Prepared) (ro : RaceOpts) (ns : List (Concurrency.POrc × Record)) :
    List (String × JVal) :=
  let races := if ro.races then p.racesOf ns else []
  let rule := if !ro.rule then [] else
    match ns.map fun (po, r) => p.ruleOf po r.mode ro.rounds ro.extension with
    | [] => []
    | [x] => [("race_rule", ruleJ x)]
    | x :: xs =>
      [("race_rule", ruleJ x),
       ("race_rule_outcomes", .arr ((group ((x :: xs).map (·.1))).map fun (o, ms) =>
          .obj (o ++ [("modes", .arr (ms.map .str))])))]
  races ++ rule

/-- The fields of a module without threads: one thread races with none (each two of its
accesses are ordered by program order), so `races` is empty in every run, `races_complete`, and
the rule poisons no read, so its run is the record's. -/
def seqRaceFields (ro : RaceOpts) (r : Record) : List (String × JVal) :=
  (if ro.races then [("races", .arr []), ("races_complete", .bool true)] else []) ++
  (if ro.rule then
    [("race_rule", .obj ([("mode", .str r.mode)] ++ r.outcome ++ [("detail", optStr r.detail),
      ("poisoned", .arr []), ("racy_other", .arr []), ("rounds", .num 0),
      ("fixpoint", .bool true), ("silenced", .arr []), ("extension_cut", .bool false)]))]
   else [])

/-! ## GPU launches (`--launch`) -/

/-- **A launch the command line asks for** (`--launch`, `--kernel`, `--launch-buf`,
`--launch-ints`, `--launch-init`): the configuration; the kernel's name (the module's first kernel
when absent); the bytes of the zero-filled buffer each pointer parameter gets; the values of the
integer parameters, in order (zero past the list); whether an `externally_initialized` global
holds its written initialiser (the environment answering its bytes) rather than zeros. -/
structure LaunchSpec where
  cfg : LaunchCfg
  kernel : Option String := none
  buf : Nat := 256
  ints : List Nat := []
  written : Bool := false

/-- Extents `x[,y[,z]]`, a missing one 1. -/
def parseDims (s : String) : Except String Dims := do
  let ns ← (s.splitOn ",").mapM fun p => match p.toNat? with
    | some n => .ok n
    | none => .error s!"--launch: not a number: {p}"
  unless ns.length ≤ 3 do throw s!"--launch: at most three extents: {s}"
  return extentsDims ns

/-- `--launch GX[,GY[,GZ]]:BX[,BY[,BZ]][:DYN]`: the grid, the group, the dynamic shared bytes. -/
def parseLaunchCfg (s : String) : Except String LaunchCfg := do
  match s.splitOn ":" with
  | [g, b] => return { grid := ← parseDims g, block := ← parseDims b }
  | [g, b, d] =>
    let some dyn := d.toNat? | throw s!"--launch: not a number: {d}"
    return { grid := ← parseDims g, block := ← parseDims b, dynShared := dyn }
  | _ => throw s!"--launch: GRID:BLOCK[:DYN], not {s}"

/-- The bytes of a global's written initialiser, read as data (`--launch-init written`): the
encoding of its value at the zero oracle in the host's state `s`, each byte's bits; a byte that is
poison or a pointer's is `0`. -/
def writtenBytes (s : St) (g : Global) : List Nat :=
  match g.init with
  | none => List.replicate g.ty.allocSize 0
  | some c =>
    match ((haveI : Who := Who.main; (c.eval : M Val)).run Orc.zero s :
        T Event (Except Outcome Val × St)) with
    | .ret _ (.ok v, _) =>
      (encode g.ty v).map fun
        | .bits x pm => if pm = 0 then x.toNat else 0
        | .frag .. | .unspec => 0
    | _ => List.replicate g.ty.allocSize 0

/-- The host's environment answers after the configuration: the bytes of each
`externally_initialized` global in the module's order (`initLaunchModule`), zeros or the written
initialisers'. -/
def launchEnvBytes (m : Module) (written : Bool) : List Nat :=
  m.globals.toList.flatMap fun g =>
    if g.kind != .externInit then [] else
    if written then writtenBytes { mem := Mem.empty } g else List.replicate g.ty.allocSize 0

/-- **The kernel's arguments** of a launch (`LaunchSpec`): a zero-filled buffer of `buf` bytes for
each pointer parameter (`launchBuffer`), the next of `ints` (or `0`) for each integer one, `+0.0`
for a floating-point one; over any launch heap `H` (`Regioned Mem`, or `Regioned PMem` under
`--races` and `--race-rule`), the same requests in the same order. -/
def launchArgs {H : Type} [LHeap H] [HeapMem H] (spec : LaunchSpec) (fn : Func) :
    Except String (MG H (List Val)) := do
  let (_, vs) ← fn.ty.params.foldlM (init := (spec.ints, ([] : List (Option Val × Ty)))) fun
    | (is, acc), .ptr _ => .ok (is, acc ++ [(none, .ptr)])
    | (is, acc), .int w =>
      .ok (is.drop 1, acc ++ [(some (.int w (.val (BitVec.ofNat w (is.headD 0)))), .int w)])
    | (is, acc), .fp f => .ok (is, acc ++ [(some (.int f.width (.val 0)), .fp f)])
    | _, t => .error s!"kernel parameter of type {repr t}"
  return vs.mapM fun
    | (some v, _) => pure v
    | (none, _) => launchBuffer (List.replicate spec.buf 0)

/-- The blocks of home space 1 of a heap, in allocation order. -/
def space1Blocks (h : Heap) : List BlockId :=
  (List.range h.blocks.size).filter fun b => (h.blocks[b]?).any (·.space == 1)

/-- A heap's bytes `[0, n)` of block `b`, in hexadecimal, `__` for a poison byte, `pp` for a
pointer's and `uu` for an unspecified one. -/
def hexBytes (h : Heap) (b : BlockId) (n : Nat) : String :=
  String.join <| ((h.toMem {}).readBytes b 0 n).map fun
    | .bits x pm =>
      if pm ≠ 0 then "__" else
      let d (k : Nat) := "0123456789abcdef".toList[k]!
      String.ofList [d (x.toNat / 16), d (x.toNat % 16)]
    | .frag .. => "pp"
    | .unspec => "uu"

/-- **The record of a finished launch**, its shared memory's heap read by `heap`: every thread
ended and the host's status success, `ret` with value `0` and the buffers' final bytes as detail
(`hexBytes`); a launch failure, its own verdict `launch-failure` with the reason
(`LaunchCfg.failure?`), never an ordinary return; a thread's outcome as `poolRecord` reads it. -/
def launchRecord {μ σ C : Type} (file : String) (spec : LaunchSpec) (kd : Kernel) (nbuf : Nat)
    (heap : μ → Heap) (out : String) : Concurrency.Out σ μ Outcome Event C Ret → Record
  | (.error (i, .err e), _) =>
    let r := endRecord file .void out (.error e, { mem := Mem.empty })
    { r with detail := some (s!"thread {i.enc}" ++ ((r.detail.map (": " ++ ·)).getD "")) }
  | (.error (i, .join u _), _) =>
    { file, verdict := "ub", stdout := out,
      ubMessage := some s!"join: thread {i.enc} joins thread {u.enc}, which it may not" }
  | (.error (i, .bar b why), _) => barRecord file out i b why
  | (.ok (), k) =>
    match (k.get .root).map (·.status) with
    | some (Concurrency.Status.done (Ret.ret v)) =>
      if v == launchFailVal then
        { file, verdict := "launch-failure", stdout := out,
          detail := some s!"launch failure: {(spec.cfg.failure? kd.launch).getD "?"}" }
      else
        let bs := space1Blocks (heap k.mem)
        let bufs := (bs.drop (bs.length - nbuf)).map (hexBytes (heap k.mem) · spec.buf)
        { file, verdict := "ret", value := .num 0, stdout := out,
          detail := some s!"buffers: {", ".intercalate bufs}" }
    | _ => { file, verdict := "timeout", stdout := out,
             detail := some "deadlock: every thread is finished or blocked, the host blocked" }

/-- **The record of a halted launch** of mode `mode`, its shared memory's heap read by `heap`:
its end's (`launchRecord`), `timeout` when the fuel ran out, `crash` when a step diverged. -/
def launchHaltRecord {Mv X μ σ C : Type} (file : String) (spec : LaunchSpec) (kd : Kernel)
    (nbuf : Nat) (mode : String) (fuel : Nat) (heap : μ → Heap) :
    Exec.Halt (Concurrency.Ev Event Mv) X (Concurrency.Out σ μ Outcome Event C Ret) → Record
  | .done evs y =>
    { launchRecord file spec kd nbuf heap (decodeOut (poolStdout evs)) y with
      mode, io := ioOf (poolTrace evs) }
  | .outOfFuel evs _ =>
    { file, mode, verdict := "timeout", stdout := decodeOut (poolStdout evs),
      io := ioOf (poolTrace evs), detail := some s!"fuel ({fuel} pool steps) exhausted" }
  | .stuck evs =>
    { file, mode, verdict := "crash", stdout := decodeOut (poolStdout evs),
      io := ioOf (poolTrace evs), detail := some "a thread step diverged" }

/-- **The fields `--races` and `--race-rule` add to a launch's record** `r` (module docstring,
*Races*): the launch of kernel `kd` of `m` over the poisoning heap, its arguments `args`, its
oracle `po` the record's: with no read poisoned, its data races (`racesFields`, the logging run's
end checked against `r`); under the rule (`ruleLaunchWith`), its run as `race_rule`. -/
def launchRaceFields (file : String) (m : Module) (spec : LaunchSpec) (kd : Kernel) (nbuf : Nat)
    (cfg : SemCfg) (fuel : Nat) (args : MG (Regioned PMem) (List Val)) (po : Concurrency.POrc)
    (ro : RaceOpts) (r : Record) : List (String × JVal) :=
  let recOf := launchHaltRecord file spec kd nbuf r.mode fuel (Concurrency.Logged.mem (A := LogEv))
  let races := if !ro.races then [] else
    let h := pLaunchWith cfg m kd.fn args po fuel []
    racesFields m [(r, h, recOf h)]
  let rule := if !ro.rule then [] else
    [("race_rule", ruleJ (ruleFields file m r.mode recOf
      (ruleLaunchWith cfg m kd.fn args po fuel ro.rounds ro.extension)))]
  races ++ rule

/-- **A launch of `file`'s kernel** (module docstring, *GPU launches*): the front end and the
checker, the kernel, its arguments, then the fuelled pool run of the launch (`runLaunchN`) under
the schedule of seed `n`, with the fields of `--races` and `--race-rule` (`launchRaceFields`). -/
def runLaunchFile (fuel : Nat) (file : String) (src : ByteArray) (spec : LaunchSpec) (n : Nat)
    (mode : String) (eo : Elab.Options := {}) (fp : FpCfg := {}) (ro : RaceOpts := {})
    (heapLimit : Option Nat := none) (exact : Bool := false) : Record :=
  let reject (stage : Stage) (what : String) : Record :=
    { file, mode, verdict := "unsupported", detail := some what, stage }
  match (do
    let raw ← (parseModuleBytes src).mapError fun e => reject .parse s!"parse: {e}"
    let m ← (elaborateWith eo raw).mapError fun e => reject .elab s!"elaborate: {e}"
    m.wf.mapError fun e => reject .wf s!"wf: {e}"
    let opts ← ((oracleArgs src).foldlM Opts.apply { fuel, fp, heapLimit, exact }).mapError
      (reject .run)
    let kd ← match spec.kernel with
      | none => match m.kernels.head? with
        | some kd => pure kd
        | none => throw (reject .run "--launch: the module has no kernel")
      | some name => match m.funcs.findIdx? (·.name == name) with
        | some f => match m.kernel? f with
          | some kd => pure kd
          | none => throw (reject .run s!"--launch: {name} is not a kernel")
        | none => throw (reject .run s!"--launch: no function {name}")
    let args ← (launchArgs (H := Regioned Mem) spec m.funcs[kd.fn]!).mapError (reject .run)
    let argsP ← (launchArgs (H := Regioned PMem) spec m.funcs[kd.fn]!).mapError (reject .run)
    pure (m, opts, kd, args, argsP) : Except Record _) with
  | .error r => r
  | .ok (m, opts, kd, args, argsP) =>
    let po := launchPOrc spec.cfg (launchEnvBytes m spec.written) (Concurrency.schedOf n)
    let nbuf := (m.funcs[kd.fn]!.ty.params.filter (· matches .ptr _)).length
    let r := launchHaltRecord file spec kd nbuf mode opts.fuel id
      (runLaunchN opts.cfg m kd.fn po opts.fuel (launchInit args { mem := Mem.empty }))
    { r with extra := launchRaceFields file m spec kd nbuf opts.cfg opts.fuel argsP po ro r }

/-! ## The verified module (`--emit-verified`) -/

/-- The verified module of a source: the text of `strip M`, its SHA-256 digest, and how much of
each alias-metadata kind the source carried (`Frontend.aliasMdCensus`). -/
structure Emitted where
  text : String
  sha256 : String
  census : AliasMdCensus

/-- **The verified module of `src`** (*The strip contract*, `Frontend.strip`). The source is parsed,
elaborated under `eo` with `requireTarget` (a proof artefact names its target: without one, `llc`
compiles for the host) and without `noAliasMd` (which the source may fail), and checked
(`Module.wf`); `strip M` is printed (`Frontend.verifiedTextOf`). Two self-checks guard the text:
it re-parses to `strip M` exactly, so the printer lost nothing of it, and it elaborates under
`eo` with `noAliasMd` to the source's module, so a proof about the source's module is a proof
about this text. A rejection of the source is its stage's `unsupported` record; a failed
self-check is `crash`. -/
def emitVerified (file : String) (src : ByteArray) (eo : Elab.Options := {}) :
    Except Record Emitted := do
  let eo := { eo with requireTarget := true }
  let reject (stage : Stage) (what : String) : Record :=
    { file, verdict := "unsupported", detail := some what, stage }
  let crash (what : String) : Record :=
    { file, verdict := "crash", detail := some s!"emit-verified: {what}" }
  let raw ← (parseModuleBytes src).mapError fun e => reject .parse s!"parse: {e}"
  let m ← (elaborateWith { eo with noAliasMd := false } raw).mapError fun e =>
    reject .elab s!"elaborate: {e}"
  m.wf.mapError fun e => reject .wf s!"wf: {e}"
  let s := strip raw
  let text := verifiedTextOf raw
  let s' ← (parseModule text).mapError fun e => crash s!"the printed module does not parse: {e}"
  unless s' == s do throw (crash "the printed module does not re-parse to the stripped module")
  let m' ← (elaborateWith { eo with noAliasMd := true } s').mapError fun e =>
    crash s!"the stripped module does not elaborate: {e}"
  unless reprStr m' == reprStr m do
    throw (crash "the stripped module does not elaborate to the source's module")
  return { text, sha256 := sha256Hex text.toUTF8, census := aliasMdCensus raw }

/-- The record of a written verified module. -/
def Emitted.render (e : Emitted) (file out : String) : String :=
  JVal.render <| .obj [("file", .str file), ("emitted", .str out), ("sha256", .str e.sha256),
    ("bytes", .num e.text.utf8ByteSize),
    ("stripped", .obj (e.census.map fun (k, n) => (k, .num n))),
    ("build", .arr ((buildRecipe out).map .str))]

/-! ## The assumptions report (`--assumptions`) -/

def accessName : Access → String
  | .none => "none" | .read => "read" | .write => "write" | .readwrite => "readwrite"

/-- `memory(…)` as LLVM writes it, the `other` kind first; `none` when it restricts nothing. -/
def memText (e : MemEffects) : Option String :=
  if e == {} then none else
  let kinds := [("argmem", e.argmem), ("inaccessiblemem", e.inaccessiblemem),
    ("errnomem", e.errnomem)].filter (·.2 != e.other)
  some s!"memory({", ".intercalate (accessName e.other :: kinds.map fun (k, a) => s!"{k}: {accessName a}")})"

/-- The function attributes the semantics reads, by their LLVM names; the allocator facts of an
external declaration (`IR.envResult`) as the semantics keeps them: `allockind` with the kinds it
reads (`alloc,zeroed`, `realloc`), `allocsize`, `"alloc-family"`. -/
def fnAttrNames (a : FnAttrs) : List String :=
  ([("mustprogress", a.mustprogress), ("nounwind", a.nounwind), ("willreturn", a.willreturn),
    ("noreturn", a.noreturn), ("nofree", a.nofree), ("nosync", a.nosync),
    ("nocallback", a.nocallback), ("speculatable", a.speculatable),
    ("norecurse", a.norecurse), ("returns_twice", a.returnsTwice)].filter (·.2)).map (·.1) ++
    (memText a.mem).toList ++
  (if a.allocZeroed then ["allockind(\"alloc,zeroed\")"] else []) ++
  (if a.allocRealloc then ["allockind(\"realloc\")"] else []) ++
  (a.allocSize.toList.map fun (n, m?) =>
    s!"allocsize({n}{(m?.map (s!", {·}")).getD ""})") ++
  (a.allocFamily.toList.map (s!"\"alloc-family\"=\"{·}\""))

/-- The parameter or return attributes the semantics reads, by their LLVM names (`sret` and
`byval` with their type's allocation size, range bounds as the unsigned values the decoder keeps),
the ABI ones (`IR.AbiAttrs`, compared between a call and its callee) included. -/
def paramAttrNames (a : ParamAttrs) : List String :=
  ([("noundef", a.noundef), ("nonnull", a.nonnull), ("writable", a.writable),
    ("noalias", a.noalias), ("readonly", a.readonly), ("writeonly", a.writeonly),
    ("readnone", a.readnone), ("nofree", a.nofree), ("nofreeobj", a.nofreeobj),
    ("returned", a.returned), ("dead_on_unwind", a.deadOnUnwind), ("zeroext", a.abi.zeroext),
    ("signext", a.abi.signext), ("inreg", a.abi.inreg), ("nest", a.abi.nest),
    ("swiftself", a.abi.swiftself), ("swiftasync", a.abi.swiftasync)].filter (·.2)).map (·.1) ++
  (a.abi.alignstack.toList.map (s!"alignstack({·})")) ++
  (if a.deadOnReturn then
    [match a.deadOnReturnBytes with | some n => s!"dead_on_return({n})" | none => "dead_on_return"]
   else []) ++
  (a.align.toList.map (s!"align {·}")) ++
  (if a.deref > 0 then [s!"dereferenceable({a.deref})"] else []) ++
  (if a.derefOrNull > 0 then [s!"dereferenceable_or_null({a.derefOrNull})"] else []) ++
  (if a.captures == .all then [] else
    let components :=
      (match a.captures.address with
        | .none => [] | .isNull => ["address_is_null"] | .all => ["address"]) ++
      (match a.captures.provenance with
        | .none => [] | .read => ["read_provenance"] | .all => ["provenance"])
    [s!"captures({", ".intercalate (if components.isEmpty then ["none"] else components)})"]) ++
  (a.range.toList.map fun (lo, hi) => s!"range({lo}, {hi})") ++
  (if a.rangeEmpty then ["range(0, 0)"] else []) ++
  (a.sret.toList.map (s!"sret({·.allocSize} bytes)")) ++
  (a.byval.toList.map (s!"byval({·.allocSize} bytes)")) ++
  (if a.initializes.isEmpty then [] else
    [s!"initializes({", ".intercalate (a.initializes.map fun (l, h) => s!"({l}, {h})")})"])

/-- How the semantics runs a call to a declaration (docs: calls, "External calls are environment
frames"; library functions, "Built-in C library functions"), in `envStep`'s order: a POSIX entry
or `syscall()`, a built-in that makes a system call through the kernel's table
(`Libc.Fn.callsOs`: `system-call`, `IR/Sem/Sys/Posix.lean`); another C library built-in
(`IR/Sem/Libc.lean`); a C++ runtime exit
function that is `unsupported` (`Eh.unmodelled?`:
`runtime-unsupported`); a C++ runtime function (`IR/Sem/Eh.lean`); a function of the thread library
at its prototype (`Decl.threadFn?`: `thread-library`), which the interpreter's thread pool runs
(`IR/Concurrency/ThreadExec.lean`) and the sequential reference semantics refuses as a library name;
a standard-library name that is `unsupported` (`Decl.isStdLib`); or an environment frame bounded by
the declaration's attributes. A declaration that may return twice (`returns_twice`,
`FnAttrs.returnsTwice`) is refused before any of these (`Callee.resolve`, `exitStep`):
`returns-twice-unsupported`; a call site so marked refuses any declaration it enters, which this
per-declaration label does not show. A jump primitive (`Sjlj.primOf`: `setjmp`, `longjmp` and their
kin, docs: non-local jumps, "Running and reporting a module that jumps") comes first: `jump`, run by the jump semantics in a module
without threads and `unsupported` in a threaded one. -/
def declKind (d : Decl) : String :=
  if (Sjlj.primOf d.name).isSome then "jump"
  else if d.attrs.returnsTwice then "returns-twice-unsupported"
  else if d.builtin?.any Libc.Fn.callsOs then "system-call"
  else if d.builtin?.isSome then "builtin"
  else if (Eh.unmodelled? d.name).isSome then "runtime-unsupported"
  else if (Eh.Fn.ofDecl? d).isSome then "runtime"
  else if d.threadFn?.isSome then "thread-library"
  else if d.isStdLib then "stdlib-unsupported"
  else "environment"

/-- The kind of volatile access instruction `i` makes, if it makes one: a `load`, `store`,
`cmpxchg` or `atomicrmw` marked `volatile`, or a call of `llvm.memcpy`, `llvm.memcpy.inline`,
`llvm.memmove` or `llvm.memset` whose `isvolatile` operand is not the constant false. -/
def volatileKind? : Inst → Option String
  | .load _ _ _ true .. => some "load"
  | .store _ _ _ _ true .. => some "store"
  | .cmpxchg _ _ _ _ _ _ true .. => some "cmpxchg"
  | .atomicrmw _ _ _ _ _ true _ => some "atomicrmw"
  | .call c =>
    let name : Option String := match c.callee with
      | .intrinsic .memcpy => some "llvm.memcpy"
      | .intrinsic .memcpyInline => some "llvm.memcpy.inline"
      | .intrinsic .memmove => some "llvm.memmove"
      | .intrinsic .memset => some "llvm.memset"
      | _ => none
    let vol := match (c.args[3]?).map (·.val) with
      | some (.const (.int _ k)) => k.toNat != 0
      | some _ => true
      | none => false
    if vol then name else none
  | _ => none

/-- The volatile accesses of a module, as (function, access kind) (`volatileKind?`). -/
def volatileAccesses (m : Module) : List (String × String) :=
  m.funcs.toList.flatMap fun f => f.blocks.toList.flatMap fun b =>
    b.insts.filterMap fun i => (volatileKind? i).map (f.name, ·)

/-- What the report says of a module's volatile accesses. -/
def volatileNote : String :=
  "a volatile access is either outside the modelled fragment (the run stops as unsupported when \
  it reaches one) or run as an access of ordinary memory: what the program shares with a device \
  or an asynchronous writer (a memory-mapped register, a signal handler, another process) is not \
  modelled, so a proof about the module assumes no such sharing (LangRef c46feed:4056-4064: a \
  volatile operation may read or modify state no regular load or store reaches, at addresses \
  that need not be memory; C17 6.7.3p8)"

/-- **The declarations that may start threads the semantics does not see** (label
`external-threads`, docs: threads and GPU launches, "Threads started outside the module"): every
declaration it runs as an environment frame (`declKind` `environment`). Such a function may start
a thread that runs the module's code, which the semantics runs as sequential callbacks on the
calling thread (`EnvFrame.step`), or one that touches memory the module can reach outside an
environment step, which the semantics lets the environment write only at its own steps
(`Mem.envApply`). A `nocallback` declaration runs none of the module's code but is listed too: what
it can reach is not a property of the declaration, since every environment step reaches the escaped
blocks and those the environment can name (`Mem.envEscape`), and a pointer it returns hands the
module the environment's own memory. The thread starts the semantics knows are run by the thread
pool (`thread-library`) or `unsupported` when called (`stdlib-unsupported`: `thrd_create`,
`std::thread`'s runtime, `clone`, the OpenMP and libgomp forks). -/
def externalThreadStarters (m : Module) : List String :=
  (m.decls.toList.filter fun d => declKind d == "environment").map (·.name)

/-- What the report says under the label `external-threads`. -/
def externalThreadsNote : String :=
  "an external function the semantics runs as an environment frame is assumed to start no thread \
  that runs the module's code or touches memory the module can reach (escaped or passed) outside \
  an environment step: the semantics runs the module code it calls back on the calling thread, one \
  callback at a time, and lets the environment write memory only at its own steps, so a race with \
  the module's accesses is not seen (a racing read returns undef, LangRef c46feed:4157-4159; a \
  racing volatile read is target-dependent, 4150-4154), nor is a write such a thread makes between \
  two of the module's reads. The thread starts the semantics knows (pthread_create, thrd_create, \
  std::thread, clone, the OpenMP and libgomp forks) are run or unsupported when called"

/-- The conversion characters of a `printf` format, in order of first appearance (`%%` is not
one): after each `%`, the flags, field width, precision and length modifier are skipped (C11
7.21.6.1p4). -/
def printfConvs (fmt : List Char) : List Char :=
  go (fmt.length + 1) fmt []
where
  go : Nat → List Char → List Char → List Char
    | 0, _, acc | _, [], acc => acc
    | n + 1, '%' :: rest, acc =>
      let rest := rest.dropWhile ("-+ #0123456789.*hljztLq".contains ·)
      match rest with
      | '%' :: r => go n r acc
      | c :: r => go n r (if acc.contains c then acc else acc ++ [c])
      | [] => acc
    | n + 1, _ :: rest, acc => go n rest acc

/-- The C-level assumptions of a call to a built-in (docs: library functions, "Built-in calls and
their C types"): `format-signedness` for `printf`'s integer conversions, `%c` among them,
`string-subobject` for `%s`, `puts`, `strlen`, `__assert_fail`'s three strings and the string
readers' strings and arrays (`memcmp` …), the string writers' (`strcpy` …, not `mempcpy` or
`bzero`), the conversions' strings (`strtol` …) and the fortified names' as their base functions'
(`__strcpy_chk` …, not `__memcpy_chk`, `__memmove_chk`, `__mempcpy_chk` or `__memset_chk`),
`c-locale` for `strcoll`, `strcasecmp`,
`strncasecmp`, `strxfrm` and the conversions,
`fp-default-env` for the built-ins whose result depends on the rounding direction
(`rint`, `nearbyint`, `sqrt`, `printf`'s floating-point conversions, and `strtod`, `strtof`,
`strtold` and `atof`), `printf-pointer-form`
for `printf`'s `%p` (glibc's `0x%lx` form), `realloc-zero-frees` for `realloc` (glibc's
`realloc(p, 0)`), `cxx-deallocation` for the C++ deallocation functions (C++'s preconditions),
`roundeven-c23` for `roundeven` (C23's and glibc's, not C17's), `string-subobject` for the
environment's searches' name and `start-not-secure` for `secure_getenv` and `__secure_getenv` (they
act as `getenv` outside secure-execution mode), `string-subobject` for the strings `strtok` and
`strtok_r` search and `strerror-glibc-text` for `strerror`.
`convs` are the format's conversions, when the
format is a constant string. -/
def cAssumptions (f : Libc.Fn) (convs : Option (List Char)) : List String :=
  let has (cs : List Char) : Bool := match convs with
    | some v => v.any cs.contains
    | none => true
  match f with
  | .printf =>
    (if has ['c', 'd', 'i', 'u', 'o', 'x', 'X'] then ["format-signedness"] else []) ++
    (if has ['s'] then ["string-subobject"] else []) ++
    (if has ['f', 'F', 'e', 'E', 'g', 'G'] then ["fp-default-env"] else []) ++
    (if has ['p'] then ["printf-pointer-form"] else [])
  | .puts | .strlen | .assertFail => ["string-subobject"]
  | .strRead .strcoll | .strRead .strcasecmp | .strRead .strncasecmp =>
    ["string-subobject", "c-locale"]
  | .strRead _ => ["string-subobject"]
  | .strWrite .strxfrm => ["string-subobject", "c-locale"]
  | .strWrite .mempcpy | .strWrite .bzero => []
  | .strWrite _ => ["string-subobject"]
  | .env .getenv => ["string-subobject"]
  | .env _ => ["string-subobject", "start-not-secure"]
  | .libState .strerror => ["strerror-glibc-text"]
  | .libState _ => ["string-subobject"]
  | .conv (.strtod _) | .conv .atof => ["string-subobject", "c-locale", "fp-default-env"]
  | .conv _ => ["string-subobject", "c-locale"]
  | .chk .memcpy | .chk .memmove | .chk .mempcpy | .chk .memset => []
  | .chk _ => ["string-subobject"]
  | .math .rint _ | .math .nearbyint _ | .math .sqrt _ => ["fp-default-env"]
  | .math (.toIntegral .roundeven) _ => ["roundeven-c23"]
  | .realloc => ["realloc-zero-frees"]
  | .delete | .deleteArr | .deleteSized | .deleteArrSized => ["cxx-deallocation"]
  | .posix op => (if op.buffer?.isSome then ["posix-buffer-r2"] else []) ++ ["os-start-r8"]
  | .syscall => ["os-start-r8"]
  | _ => []

/-- What each C-level assumption says, and how it can be discharged. -/
def cAssumptionNotes : List (String × String) :=
  [("posix-buffer-r2", "R2: the buffer of read, write, fstat, clock_gettime and getrandom points \
      into a live object valid for the whole length the call declares (count, buflen, the 144 \
      bytes of struct stat, the 16 of struct timespec), writable when the call writes it (POSIX's \
      arguments read with C17 7.1.4p1's array clause); Linux copies only the bytes it moves and \
      answers EFAULT for an unmapped page, so the semantics makes UB of calls Linux may run \
      (IR/Sem/Sys/Posix.lean, checkBuffer)"),
   ("os-start-r8", "R8: the process starts with descriptors 0, 1 and 2 open on outside streams 0, \
      1 and 2 and no other, their modes and the process's ids drawn from the environment or set by \
      --os-config, until the start link answers the whole table (IR/Sem/Sys/Start.lean, startOf); \
      the system calls run on the main thread only, unsupported on another (IR/Sem/Sys/Gate.lean)"),
   ("format-signedness", "an integer argument has the C type its conversion takes (C11 \
      7.21.6.1p8-9: %c/%d/%i int, %u/%o/%x/%X unsigned int), UB otherwise in C; IR integers carry \
      no signedness, so the IR call is defined (clang emits the same IR for %u of 4294967295u \
      and of -1) and the semantics prints the bits as the conversion reads them \
      (IR/Sem/Libc/Format.lean, intArg). Discharged statically by \
      clang -Wformat -Wformat-signedness -Werror=format on the C source"),
   ("string-subobject", "the string is a NUL-terminated array within its C sub-object (C11 \
      7.21.6.1p8 %s, 7.21.7.9 puts, 7.24.6.3 strlen; __assert_fail's strings, which glibc prints \
      with %s; the strings the conversions read, C17 7.22.1); the semantics bounds the read by the \
      allocation (IR/Memory/CStr.lean, readCStr), so a member array without its NUL running into \
      the next member is defined here. Not checkable from the IR: a stated assumption"),
   ("c-locale", "the program runs in the \"C\" locale, the one a C program starts in (C17 \
      7.11.1.1p4): strcoll compares as strcmp, and strcasecmp and strncasecmp compare the bytes \
      converted to lower case, A-Z only (POSIX, \"In the POSIX locale\"; IR/Sem/Libc/StrRead.lean), \
      strxfrm transforms a string to itself (IR/Sem/Libc/StrWrite.lean), and the conversions read \
      the C locale's white space, subject forms and decimal point (C17 7.22.1.3p6, 7.22.1.4p6; \
      IR/Sem/Libc/Conv.lean). A call of setlocale is an external call the semantics does not follow, so it may change \
      the locale unseen. A stated assumption"),
   ("fp-default-env", "the floating-point environment is the default one when the call runs: \
      rounding to nearest, ties to even (C17 7.12.9.3-4 rint and nearbyint, F.10.4.5 sqrt, F.5 \
      strtod, strtof, strtold and atof: the current rounding direction). The semantics computes \
      in the default environment (IR/Sem/Libc/Math.lean, execMath; IR/Sem/Libc/Conv.lean, \
      strtodNum), as LLVM assumes for its floating-point math (LangRef \
      c46feed:4340-4346); an external call may change the rounding direction (fesetround) and \
      the semantics does not see it. A stated assumption"),
   ("printf-pointer-form", "%p prints glibc's form: (nil) for a null pointer, 0x and the address \
      in lower-case hexadecimal (0x%lx) for a pointer without provenance: C17 7.21.6.1p8 leaves \
      the form implementation-defined. %p of a pointer with provenance is unsupported \
      (IR/Sem/Libc/Format.lean, deferredConv). A stated fact of the target"),
   ("realloc-zero-frees", "realloc(p, 0) of a non-null p frees the block and returns a null \
      pointer, without setting errno: glibc's manual, \"if newsize is zero realloc frees the \
      block and returns NULL\", where C17 7.22.3p1 leaves a zero size implementation-defined. \
      The call is free's (a pointer malloc did not return, or a freed one, is UB, C17 7.22.3.5p3) \
      (IR/Sem/Libc/Stdlib.lean, execAlloc). A stated fact of the target"),
   ("cxx-deallocation", "operator delete and operator delete[], and their sized forms, are the \
      C++ standard's: a pointer that is not null and not the start of a live block the matching \
      operator new form allocated (with or without an alignment parameter as the allocation had), \
      or a size other than the allocation's, breaks the function's precondition, UB \
      ([new.delete.single], [new.delete.array], [res.on.required]); malloc's blocks are not \
      operator new's ([c.malloc]). Where C++ leaves the pairing open (operator delete of an \
      operator new[] block, whose default form returns operator new's; free of an operator new \
      block, which may or may not come from malloc; an exception object) the call is unsupported \
      (IR/Sem/Libc/Base.lean, cxxMismatch, cxxUnsettled). A stated fact of the C++ runtime"),
   ("roundeven-c23", "roundeven rounds to the nearest integer, halfway cases to even, whatever \
      the rounding direction: C23 7.12.9.8's roundeven and glibc's (\"from TS 18661-1:2014 and TS \
      18661-3:2015 ... they round halfway cases to even instead of away from zero\"), which \
      LLVM recognises by name; C17 has no such function. The semantics computes llvm.roundeven \
      (IR/Sem/Libc/Math.lean). A stated fact of the target"),
   ("start-not-secure", "the process does not run in secure-execution mode: it is not \
      set-user-ID or set-group-ID and has no file capabilities (Linux's AT_SECURE auxiliary value \
      is 0), as the interpreter's start state is not. secure_getenv and __secure_getenv then act \
      as getenv; in that mode they return a null pointer (glibc's manual, secure_getenv) \
      (IR/Sem/Libc/Getenv.lean). A stated fact of the start state"),
   ("strerror-glibc-text", "strerror's messages are glibc's on x86-64 Linux (\"Success\" for \
      0, \"No such file or directory\" for ENOENT ..., \"Unknown error N\" for a number it \
      names no message for, N in decimal and signed): C17 7.24.6.2p4 makes them locale-specific \
      and leaves them to the implementation, and musl's differ (\"No error information\" for 0 \
      and for an unknown number). Each call returns a fresh read-only block holding the message and \
      frees the previous call's, so an access through an earlier result is UB (POSIX strerror, ledger \
      row L14) (IR/Sem/Libc/LibState.lean). A stated fact of the target")]

/-- **The C-level assumptions of a call to a jump primitive** (docs: non-local jumps, "Running and reporting a module that jumps"):
for a `setjmp` of C's kind, `setjmp-context` and `setjmp-vm-scope` always, and `setjmp-locals` when
the calling function is not `optnone` (`optnone`); for a jump of C's kind in a module that declares
a C++ runtime function (`cxx`), `cxx-longjmp-destructors`. TinyGo's pair takes none here. -/
def jumpAssumptions (p : Sjlj.Prim) (optnone cxx : Bool) : List String :=
  match p with
  | .set _ true _ =>
    ["setjmp-context", "setjmp-vm-scope"] ++ (if optnone then [] else ["setjmp-locals"])
  | .jump _ true _ => if cxx then ["cxx-longjmp-destructors"] else []
  | _ => []

/-- The calls of jump primitives in a module's functions, as (callee, its assumptions)
(`jumpAssumptions`), those with none left out. -/
def jumpCalls (m : Module) : List (String × List String) :=
  let cxx := m.decls.any fun d => (Eh.Fn.ofDecl? d).isSome || (Eh.unmodelled? d.name).isSome
  m.funcs.toList.flatMap fun f => f.blocks.toList.flatMap fun b => b.insts.filterMap fun i =>
    match i with
    | .call c => match c.callee with
      | .external d => do
        let dc ← m.decls[d]?
        let p ← Sjlj.primOf dc.name
        let ks := jumpAssumptions p f.attrs.optnone cxx
        guard !ks.isEmpty
        return (dc.name, ks)
      | _ => none
    | _ => none

/-- What each assumption of a jump primitive's call says, and how it can be discharged. -/
def jumpAssumptionNotes : List (String × String) :=
  [("setjmp-context", "setjmp is invoked only in a context C17 7.13.1.1p4 allows: the whole \
      controlling expression of a selection or iteration statement; one operand of an equality or \
      relational operator whose other operand is an integer constant expression, the comparison \
      being that whole controlling expression; the operand of unary ! forming that whole \
      controlling expression; or a whole expression statement, possibly cast to void. Any other \
      context is UB (C17 7.13.1.1p5), and the IR keeps no trace of the context. A stated \
      assumption, to be checked on the C source's syntax tree"),
   ("setjmp-vm-scope", "no longjmp returns to a setjmp invoked within the scope of an identifier \
      of variably modified type after execution has left that scope (C17 7.13.2.1p2). A scope \
      that allocates (a variable-length array) shows in the IR through llvm.stacksave and \
      llvm.stackrestore, and the landing refuses it as unsupported; one that allocates nothing \
      (a pointer to a variable-length array) leaves no trace. A stated assumption, to be checked \
      on the C source's syntax tree"),
   ("setjmp-locals", "a non-volatile local object of the function that calls setjmp, changed \
      between the setjmp and the longjmp, is not read after the longjmp (C17 7.13.2.1p3: its \
      value is indeterminate). The semantics checks C's rule only in an optnone function, where \
      the landing makes such an object's written bytes poison; elsewhere it applies LLVM's \
      narrower rule, which makes poison only the objects hidden from the jumping call \
      (IR/Sjlj/Hooks.lean, landMemory). Discharged by compiling the caller at -O0 (optnone)"),
   ("cxx-longjmp-destructors", "a longjmp skips no non-trivial destructor of an object with \
      automatic storage duration: C++ makes a setjmp/longjmp pair UB if replacing them by catch \
      and throw would invoke one ([csetjmp.syn]p2). The semantics makes UB a jump past an invoke \
      whose landing pad has a cleanup or a catch clause (IR/Sjlj/Hooks.lean, endPending); a \
      destructor the IR does not reach through such a pad is not seen. A stated assumption of \
      the C++ source")]

/-- **The module's output may ignore its descriptor table** (`envNotes`' `output-off-main-thread`):
it declares a POSIX entry or `syscall()` (`Libc.Fn.callsOs`) and an output built-in, and may run
another thread. -/
def outputOffMain (m : Module) : Bool :=
  m.mayRunThreads && m.decls.any (·.builtin?.any Libc.Fn.callsOs) &&
    m.decls.any (·.builtin?.any fun f => f == .puts || f == .putchar || f == .printf ||
      f == .assertFail)

/-- What the report says under the module-level environment labels (`env_assumptions`, docs: limits,
"Assumptions about the environment"): the stack, the floating-point environment, `nosync`
against the built-ins, and output off the main thread. -/
def envNotes : List (String × String) :=
  [("output-off-main-thread", "puts, putchar, printf and __assert_fail on a thread other than the \
      main one write to outside streams 1 and 2 whatever the main thread's descriptor table holds \
      (a close(1) included): the OS state is the main thread's alone until it is shared \
      (IR/Sem/Libc/Base.lean, outTarget)"),
   ("stack-size", "the stack never runs out: without a stack budget an alloca or a call's byval \
      copy fails only when no address is left (outcome oom), where LangRef makes insufficient \
      stack space UB (LangRef c46feed:12322-12323). SafeCall assumes it; SafeCallWithin bounds \
      the stack instead (IR/Memory/Budget.lean)"),
   ("fp-default-env", "the floating-point environment stays the default one (rounding to \
      nearest, ties to even; subnormals kept) while the module's floating-point operations and \
      math built-ins run, although an external call may change it (fesetround, a denormal \
      mode): LangRef's floating-point semantics assumes it (LangRef c46feed:4340-4346), and C17 \
      7.6.1p2 makes running code translated with FENV_ACCESS off under another mode UB"),
   ("cxx-runtime-effects", "the C++ runtime functions the semantics runs (__cxa_allocate_exception, \
      __cxa_free_exception, __cxa_throw, __cxa_begin_catch, __cxa_end_catch, \
      __cxa_get_exception_ptr, __cxa_atexit) access what the Itanium C++ ABI says they do: the \
      allocator, the caught-exceptions stack, the uncaught-exception count and the exit-handler \
      list as inaccessible memory, the exception's header through their argument, and never \
      errno; a calling function's memory(...) that excludes those writes makes the call UB, one \
      that excludes the reads makes it unsupported, and so does nosync in a module that may run \
      another thread for those that may synchronise (IR/Sem/Eh.lean, Fn.effects, Fn.maySync; \
      IR/Sem/Libc/Base.lean, runtimePending). A stated fact of the C++ runtime"),
   ("cxx-replacement", "a definition of a replaceable C++ allocation function (operator new, \
      operator delete, their array, sized, aligned and nothrow forms) is the program's replacement \
      (C++ [replacement.functions]) and meets the required behaviour C++ states for it (an \
      operator new returns a non-null pointer to suitably aligned storage of the size asked for, \
      or throws std::bad_alloc; [new.delete.single], [new.delete.array]): a replacement that does \
      not makes the program's behaviour undefined ([res.on.functions]), which the semantics, \
      running the module's body, does not check. A default form that would call a replacement, or \
      be handed its blocks, is unsupported (IR/Syntax/Builtin.lean, Module.replaces?). A stated \
      fact of the C++ runtime"),
   ("libc-replacement", "the module's definitions of other C library functions a call LLVM \
      writes may reach (puts for printf, memset for a zeroing loop, fmod for frem; \
      Elab.libcEmitted), its definition of malloc where LLVM's dead-store elimination may \
      replace a call of it and a zeroing memset with a call of the C library's calloc \
      (Elab.mallocSwapLive), and its own strdup and strndup that a call LLVM recognises may \
      reach (Elab.strdupRecognised), all listed in libc_replacements, behave as the C library's \
      functions: on every call, written in the module or by LLVM, the result is one the library \
      function may give (a block the library's free and realloc accept), the memory touched is \
      memory the library function may touch (its arguments, the blocks it returns, and allocator \
      state that only the allocator's functions read or write), and the behaviour is undefined \
      where the library function's is (nowhere for malloc and calloc), which the semantics, \
      running the body, sees only through the body's own. C17 7.1.3 makes a program that defines \
      these names undefined. For puts, memset and fmod, a call LLVM writes replaces a construct \
      the semantics runs with its own undefined behaviour, and a module whose own calls of the \
      function would run under the library's attributes is refused (Elab.checkLibcEmitted). For \
      malloc, the swap runs the library's calloc where the semantics runs the module's malloc. \
      For strdup and strndup, a recognised call runs the module's body, which LLVM treats as an \
      allocator (it erases an unused call and reads the result as a fresh block), a fact the \
      semantics has no form for yet. The module's other definitions under malloc, calloc, strdup \
      and strndup are not under this assumption: where LLVM may write a call to one or give it the library's attributes the \
      front end refuses the module (Elab.checkEmittedCalls, X1 to X3, X7, X10), and otherwise \
      the semantics' run of its body is exact. A stated assumption on the module's source"),
   ("sync-zero-initialiser", "a mutex or condition variable that no pthread_mutex_init or \
      pthread_cond_init initialised and whose words are all zero (glibc's PTHREAD_MUTEX_INITIALIZER \
      and PTHREAD_COND_INITIALIZER are, and so is an object left without initialiser or copied from \
      a free, unused one, for a condition variable one no call initialised) was initialised \
      statically if its first call uses it, and was not if its first call initialises it. POSIX \
      makes a use of an object never initialised or of a copy UB \
      (pthread_mutex_lock, XSH 2.9.9) and an initialisation of an initialised one UB \
      (pthread_mutex_init), which the IR cannot tell from a static initialiser; the registry of \
      initialised objects decides every other case. A mutex's kind word (glibc's __kind, the int \
      at offset 16) gives its type: 2, the error-checking static initialiser's, is read as \
      such; 3, glibc's adaptive one, as a mutex that checks no owner (glibc's code: a relock \
      blocks; an unlock or a condition wait by a thread that does not hold it is unsupported); 1, \
      the recursive one, is unsupported, as is an initialisation over a kind word that is not \
      zero \
      (IR/Concurrency/ThreadLib.lean, syncZeroReading, syncMutexKind, syncKindWhy)"),
   ("errno-on-failure-only", "a built-in writes errno only on the failure paths the semantics \
      models (a null result of malloc, calloc or realloc at a nonzero size; an output error of \
      puts, putchar or printf; a POSIX entry that fails; printf above INT_MAX; ERANGE of a range \
      error of the strtol and strtod families, and EINVAL, or nothing, on an empty subject, an \
      environment choice), \
      where it judges the write against memory(...) \
      and, in a linked program, stores the error number in the initial thread's errno object \
      (IR/Sem/Libc/Base.lean, errnoSet). C17 7.5p3 and POSIX XSH 2.3 let any library function \
      set errno on success too, and a C library may (glibc's stdio saves and restores errno; a \
      malloc that succeeds after a failed attempt may leave it set; at size 0 POSIX makes the \
      result implementation-defined and EINVAL a may-fail error, and glibc sets ENOMEM when \
      malloc(0) fails): this is the semantics' \
      fixed fact, not a checked property of glibc. Under a memory(...) without errnomem: write, \
      a call that succeeds is defined only under it")]

/-- Whether instruction `i` computes in the floating-point environment: an `fadd` … `frem`, an
`fcmp` (a subnormal operand may be flushed), or a floating-point conversion. `fneg` only flips the
sign bit. -/
def Inst.usesFpEnv : Inst → Bool
  | .fbin .. | .fcmp .. | .fcast .. => true
  | _ => false

/-- The calls of a raw module (`call` and `invoke`), with their callee's name when direct. -/
def rawCalls (rm : Raw.Module) : List (Raw.Name × Raw.Call) :=
  rm.functions.flatMap fun f => (f.body.getD []).flatMap fun b =>
    let calls := b.insts.filterMap fun s => match s.op with
      | .call _ _ c => some c
      | _ => none
    let calls := calls ++ match b.term.op with
      | .invoke c .. => [c]
      | _ => []
    calls.filterMap fun c => match c.callee with
      | .global n => some (n, c)
      | _ => none

/-- **The uses of a built-in that take the `library-linked` assumption** (docs: library functions,
"Functions linked under a C library name"), as (calling function, callee, reason). The semantics
runs a built-in's semantics for every call that reaches its declaration
(`Decl.builtin?`); LangRef makes that the C library's behaviour only for a direct call it
recognises (`LangRef c46feed:14373-14377`), and for a C++ allocation function never. So the
semantics assumes the function linked under the name is the C library's, or the C++ runtime's
default one, for:
* a direct call LLVM does not recognise (`Elab.unrecognisedLibCall?`: `nobuiltin` without a
  `builtin` call site, a caller with `"no-builtins"` or `"no-builtin-<name>"`);
* an indirect call that may reach the built-in: its declaration's address is used other than as a
  direct callee (`Elab.addressUses`), or the module makes an indirect call and the environment,
  which can name every declaration, may hand it the address; the calling
  function is not known (`""`);
* a direct call of a replaceable C++ allocation function (`operator new`, `operator delete` and
  their array and sized forms), recognised or not: C++ lets another module replace it. -/
def libraryLinkedUses (rm : Raw.Module) (m : Module) : List (String × String × String) :=
  let taken := Elab.addressUses rm
  let cxxAlloc (f : Libc.Fn) : Bool :=
    f matches .new | .newArr | .delete | .deleteArr | .deleteSized | .deleteArrSized
  let direct := rm.functions.flatMap fun f => (f.body.getD []).flatMap fun b =>
    let calls := b.insts.filterMap fun s => match s.op with
      | .call _ _ c => some c
      | _ => none
    let calls := calls ++ match b.term.op with
      | .invoke c .. | .callBr c .. => [c]
      | _ => []
    calls.filterMap fun c => do
      let .global n := c.callee | none
      let d ← m.decls.find? (·.name == Elab.nameStr n)
      let bf ← d.builtin?
      let declNb := rm.functions.any fun g =>
        g.name == n && g.body.isNone && g.fnAttrs.contains (.enum "nobuiltin")
      match Elab.unrecognisedLibCall? f.fnAttrs declNb c.fnAttrs d.name with
      | some why => return (Elab.nameStr f.name, d.name, why)
      | none =>
        if cxxAlloc bf then
          return (Elab.nameStr f.name, d.name, "a replaceable C++ allocation function")
        else none
  let indirectCall := rm.functions.any fun f => (f.body.getD []).any fun b =>
    let ind (c : Raw.Call) : Bool := !(c.callee matches .global _)
    b.insts.any (fun s => match s.op with | .call _ _ c => ind c | _ => false) ||
      match b.term.op with
      | .invoke c .. | .callBr c .. => ind c
      | _ => false
  let indirect := m.decls.toList.filterMap fun d => do
    let _ ← d.builtin?
    if taken.contains (.named d.name) then
      return ("", d.name, "its address is taken: an indirect call, which LLVM does not recognise, \
        may reach it")
    else if indirectCall then
      return ("", d.name, "the environment may pass its address: an indirect call, which LLVM \
        does not recognise, may reach it")
    else none
  direct ++ indirect

/-- What the report says under the label `no-nonlocal-jump`, for a module with an external function
the semantics runs as an environment frame (docs: calls, "No non-local jumps from the
environment"). -/
def noNonlocalJumpNote : String :=
  "an external function the semantics runs as an environment frame is assumed never to transfer \
  control non-locally: it returns, unwinds, exits, aborts, runs forever or calls back, and never \
  jumps into an outer frame (a longjmp past the module's frames), an end LangRef's willreturn \
  allows (LangRef c46feed:2535-2537). The UB of a call to a noreturn willreturn nounwind external \
  rests on it"

/-- What the report says under the label `library-linked`. -/
def libraryLinkedNote : String :=
  "a function linked under a C library name is the C library's, and a replaceable C++ \
  allocation function the module does not define is the C++ runtime's default one: the \
  semantics runs the built-in, with its C17 undefined behaviour, for every call that reaches the \
  declaration, also where LangRef does not make that behaviour the call's (LangRef \
  c46feed:14373-14377 covers direct calls LLVM recognises): a call LLVM does not recognise \
  (nobuiltin without a builtin call site, a caller with \"no-builtins\" or \"no-builtin-<name>\", \
  as Clang's -fno-builtin and -ffreestanding emit; LangRef c46feed:2401-2406), an indirect call \
  through the declaration's address, and every call of operator new or delete. A replacement \
  linked under the name (a freestanding memcpy, an operator new replaced in another module) is \
  not modelled"

/-- What the report says under the label `alloc-variant-zeroed`, for a module that names the
zeroed variants `vs` (`Elab.zeroedVariants`;
docs: attributes and operand bundles, "The zeroed variant of an allocator"). -/
def allocVariantZeroedNote (vs : List String) : String :=
  "a function that \"alloc-variant-zeroed\" names on a function or a call site, and that the \
  module does not define, behaves as the callee it annotates followed by zeroing the memory that \
  callee returns, on the same arguments: LangRef states it (LangRef c46feed:2168-2171), and so \
  does Rust of GlobalAlloc::alloc_zeroed, the attribute's main producer (\"behaves like alloc, \
  but also ensures that the contents are set to zero before being returned\"). LLVM's \
  dead-store elimination may replace such a direct call, of a function other than the C \
  library's malloc, followed by a memset of zeros of as many bytes as its first argument, with a \
  call of the variant on the same arguments (tryFoldIntoCalloc, \
  DeadStoreElimination.cpp:2267-2352 at llvmorg-23.1.6), while the semantics runs the call and \
  the memset. A variant the module defines is refused \
  (Frontend/Elab/Module.lean, checkZeroedVariants). Named here: " ++ ", ".intercalate vs

/-- The constant string a call argument names directly (`ptr @.str`, a global with a `c"…"`
initializer), up to its first NUL. -/
def constString? (rm : Raw.Module) (a : Raw.Arg) : Option (List Char) := do
  let .global n := a.val | none
  let g ← rm.globals.find? (·.name == n)
  let .cstring bs ← g.init | none
  return (bs.toList.takeWhile (· != 0)).map fun b => Char.ofNat b.toNat

/-- What each link-level assumption says (docs: modules and global values, "Link-level
assumptions"). -/
def linkNotes : List (String × String) :=
  [("odr_definitions", "a linkonce_odr or weak_odr definition may be replaced at link time by \
      another module's, assumed equivalent (the one-definition rule); the semantics runs this \
      module's, and only the alignment such a replacement guarantees is assumed for its block"),
   ("declaration_sections", "a declaration placed in a section: the definition the linker \
      resolves it to is assumed to be the one the semantics models as the environment, \
      whatever the section"),
   ("aliases", "an alias denotes its aliasee (LangRef c46feed:1109-1111, 1131-1134); one with an \
      interposable linkage, or unnamed_addr of an object whose address is observable, is \
      rejected where used"),
   ("interposable_definitions", "under the SemanticInterposition module flag a definition that \
      is not dso_local may be replaced at load time by another module's (LLVM does not inline \
      it); the semantics runs this module's: it assumes this module's definitions are the ones \
      that run")]

/-- **The link-level facts of a module** (`--assumptions`, `link`): what a proof takes from the
other modules of the program, from the raw module. `odr` definitions (`linkonce_odr`,
`weak_odr`); declarations with a `section`; the aliases (name, linkage, aliasee, `unnamed_addr`);
whether the `SemanticInterposition` module flag is set and, if so, the definitions it makes
interposable (not `dso_local`, `Elab.symDsoLocal`); and `notes` for the categories that are not
empty (`linkNotes`). -/
def linkReport (rm : Raw.Module) : JVal :=
  let si := Elab.semanticInterposition rm
  let name (n : Raw.Name) : JVal := .str (Elab.nameStr n)
  let isOdr (s : Raw.Symbol) : Bool :=
    s.linkage == some .linkonce_odr || s.linkage == some .weak_odr
  let defs : List (Raw.Name × Raw.Symbol) :=
    (rm.globals.filter (·.init.isSome)).map (fun g => (g.name, g.sym)) ++
    (rm.functions.filter (·.body.isSome)).map (fun f => (f.name, f.sym))
  let odr := (defs.filter (isOdr ·.2)).map (name ·.1)
  let sections : List JVal :=
    ((rm.globals.filter (·.init.isNone)).filterMap fun g => g.section.map (g.name, ·)) ++
    ((rm.functions.filter (·.body.isNone)).filterMap fun f => f.section.map (f.name, ·))
    |>.map fun (n, sec) => .obj [("name", name n), ("section", .str sec)]
  let aliases := rm.aliases.map fun a => JVal.obj
    [("name", name a.name), ("ifunc", .bool a.ifunc),
     ("linkage", optStr (a.sym.linkage.map Raw.Linkage.text)),
     ("aliasee", .str a.aliasee.text), ("unnamed_addr", .bool a.sym.unnamedAddr.isSome)]
  let interposable := if si then
      ((defs ++ rm.aliases.map fun a => (a.name, a.sym)).filter
        (!Elab.symDsoLocal ·.2)).map (name ·.1)
    else []
  let present := [("odr_definitions", !odr.isEmpty), ("declaration_sections", !sections.isEmpty),
    ("aliases", !aliases.isEmpty), ("interposable_definitions", !interposable.isEmpty)]
  .obj [("odr_definitions", .arr odr), ("declaration_sections", .arr sections),
    ("aliases", .arr aliases), ("semantic_interposition", .bool si),
    ("interposable_definitions", .arr interposable),
    ("notes", .obj (linkNotes.filter (fun (k, _) => present.contains (k, true)) |>.map
      fun (k, v) => (k, .str v)))]

/-- Whether a module computes in the floating-point environment (`fp-default-env`): a
floating-point instruction (`Inst.usesFpEnv`), a call of a `<math.h>` built-in, a `printf` with a
floating-point conversion (or a format that is not a constant), or a call of a floating-point
intrinsic (a name `llvm.…` naming a floating-point type: `llvm.sqrt.f64`,
`llvm.fma.v4f32`). -/
def usesFpEnv (rm : Raw.Module) (m : Module) : Bool :=
  let fpIntrinsic (n : Raw.Name) : Bool :=
    let s := Elab.nameStr n
    s.startsWith "llvm." && ["f16", "f32", "f64", "f80", "f128"].any fun t => (s.splitOn t).length > 1
  let fpPrintf (n : Raw.Name) (c : Raw.Call) : Bool :=
    Elab.nameStr n == "printf" && (cAssumptions .printf
      ((c.args.head?.bind (constString? rm)).map printfConvs)).contains "fp-default-env"
  m.funcs.any (·.blocks.any (·.insts.any Inst.usesFpEnv)) ||
    m.decls.any (fun d => d.builtin? matches some (.math ..)) ||
    m.decls.any (fun d => d.builtin? == some .printf &&
      (Elab.addressUses rm).contains (.named d.name)) ||
    (rawCalls rm).any fun (n, c) => fpIntrinsic n || fpPrintf n c

/-- Whether the module declares a mutex or condition-variable function (`Decl.threadFn?`), whose
objects the registry of initialised objects judges, under `sync-zero-initialiser` for an object
whose words are all zero (`syncZeroReading`). -/
def declaresSyncObjects (m : Module) : Bool :=
  m.decls.toList.any fun d => d.threadFn?.any fun f =>
    [ThreadFn.mutexInit, .mutexDestroy, .mutexLock, .mutexTrylock, .mutexUnlock, .condInit,
      .condDestroy, .condWait, .condSignal, .condBroadcast].contains f

/-- **The alias table's static counts** (`--assumptions`, `alias_table`): the statements with alias
metadata the table holds (what the default run judges), the table's check against the module
(`AATable.check`), the attached tags, the `noalias` and `undecided` pairs, the tags LangRef gives no
meaning (`unknown`), the tags on calls and with the constant flag, and per kind the statements whose
execution the default run answers `unsupported` (`AAKind`: `!tbaa.struct` copies with and without
gaps, scoped metadata of a module with both carriers, access groups a parallel loop lists, the
constant flag, a tag on a call other than the memory intrinsics). -/
def aliasTableJ (m : Module) (T : AATable) : JVal :=
  let mds := T.stmts.map (·.2)
  let unknown := (mds.filterMap fun md => match md.tbaa with
    | some (.unknown n) => some n
    | _ => none).eraseDups
  let kinds (k : AAKind → Bool) : JVal := .num (mds.filter (·.unjudged.any k)).length
  .obj [("statements", .num T.stmts.length),
        ("check", match T.check m with
          | .ok _ => .str "ok"
          | .error e => .str e),
        ("tags", .num T.tags.length), ("noalias_pairs", .num T.noaliasPairs.length),
        ("undecided_pairs", .num T.undecidedPairs.length), ("unknown_tags", .num unknown.length),
        ("call_tags", .num (mds.filter (·.onCall)).length),
        ("constant_tags", .num (mds.filter (·.const)).length),
        ("unjudged", .obj [("tbaa.struct", kinds (· matches .tbaaStruct false)),
          ("tbaa.struct_gaps", kinds (· matches .tbaaStruct true)),
          ("scoped", kinds (· matches .scoped)), ("access.group", kinds (· matches .accessGroup)),
          ("constant", kinds (· matches .constTag)), ("call", kinds (· matches .callTag))])]

/-- **The assumptions report of a module** (`--assumptions`): what a proof about it takes from
outside the module, statically. The target (whether the layout and triple were stated or are
read as x86-64 Linux; `datalayout_defaulted` is information, not an assumption: a module without
a layout means the same under LangRef's default specifications and x86-64's, or the front end
rejects it, `Elab.checkDefaultLayout`, docs: modules and global values, "Modules without a data
layout or triple"), the alias metadata the verified module drops (`Frontend.strip`,
`--emit-verified`; `alias_metadata_dropped`) and what the default run judges of it (`alias_table`,
`aliasTableJ`), the `noalias.scope.decl` calls it keeps as no-ops, the link-level facts
(`linkReport`), every function declaration with how the semantics runs it (`declKind`), the
attributes it reads and whether it has `!callback`, every global declaration with the size and
alignment of the block the semantics gives it (a smaller definition is UB, LangRef c46feed:901-905)
and whether it is a C library data symbol (`StdLib.dataNames`), the calls to built-ins with C-level
assumptions (`cAssumptions`) and the calls to jump primitives with theirs (`jumpCalls`), the
volatile accesses (`volatileAccesses`, `volatileNote`), and the
declarations that may start threads the semantics does not see, every environment frame
(`externalThreadStarters`), under the
label `external-threads` (`env_assumptions`), with the module-level environment labels (`envNotes`:
`stack-size` always, `fp-default-env` for a module that computes in the floating-point environment
(`usesFpEnv`), `sync-zero-initialiser` for a module that declares a mutex or
condition-variable function (`declaresSyncObjects`), `cxx-runtime-effects` for a module that
declares a C++ runtime function the semantics runs (`Eh.Fn.ofDecl?`), `cxx-replacement` for one that
defines a replaceable C++ allocation function (`StdLib.cxxReplaceable`), `libc-replacement` for
one whose `malloc` a swap for the C library's `calloc` may reach, whose own `strdup` or `strndup` a
call LLVM recognises may reach, or that defines another C library
function a call LLVM writes may reach (`Elab.libcReplacements`, listed under
`libc_replacements`), `errno-on-failure-only`
for one that declares a built-in; `library-linked` for the uses of
built-ins that take the C library or C++ runtime as linked, `libraryLinkedUses`, listed under
`library_linked_uses`; `alloc-variant-zeroed` for one that names a zeroed variant
(`Elab.zeroedVariants`); with an environment frame, `no-nonlocal-jump`; and the labels of the cuts
the module takes, `callbacks-within-attributes` and `cxx-main-not-called` (`Module.envCutNotes`));
the bound the blocks' addresses lie
below (`target.address_bound`, `Target.layout`); the global definitions without `align` and the
alignment the semantics gives them (`global_alignment`); and the definitions under a C library
name that run their body (`libc_definitions`). The verdict is
`ok`, or `volatile` for a module with a volatile access, which the semantics does not model as
such. The front end's rejection, if any, is reported with what the raw module shows. -/
def assumptions (file : String) (src : ByteArray) (eo : Elab.Options := {}) : JVal :=
  match parseModuleBytes src with
  | .error e => .obj [("file", .str file), ("verdict", .str "unsupported"),
      ("stage", .str "parse"), ("detail", .str s!"parse: {e}")]
  | .ok rm =>
    let target : JVal := .obj [("datalayout", optStr rm.dataLayout),
      ("triple", optStr rm.triple), ("datalayout_defaulted", .bool rm.dataLayout.isNone),
      ("triple_defaulted", .bool rm.triple.isNone),
      ("proof_target", .bool (rm.dataLayout.isSome && (rm.triple.any Elab.strictTripleOk))),
      -- Blocks lie below this address (`Target.layout` of the module's target).
      ("address_bound", .num (Target.layout
        (if rm.triple.any (·.startsWith "nvptx") then .nvptx else .x86)).top)]
    let census := aliasMdCensus rm
    let scopeDecls := ((rawCalls rm).filter
      (·.1 == .named "llvm.experimental.noalias.scope.decl")).length
    let raw : List (String × JVal) := [("file", .str file), ("target", target),
      ("alias_metadata", .obj (census.map fun (k, n) => (k, .num n))),
      ("alias_metadata_dropped", .bool (census.present.length > 0)),
      ("noalias_scope_decls", .num scopeDecls), ("link", linkReport rm)]
    let checked := do
      let m ← (elaborateWith eo rm).mapError (s!"elaborate: {·}", Stage.elab)
      m.wf.mapError (s!"wf: {·}", Stage.wf)
      return m
    match checked with
    | .error (e, stage) => .obj (raw ++ [("verdict", .str "unsupported"),
        ("stage", .str stage.name), ("detail", .str e)])
    | .ok m =>
      let attrs (as : List String) : JVal := .arr (as.map .str)
      -- A declaration's `!callback` restricts the environment, like its attributes.
      let callback (d : Decl) : Bool := rm.functions.any fun f =>
        Elab.nameStr f.name == d.name && f.md.any (·.1 == "callback")
      let fns := m.decls.toList.map fun d => JVal.obj
        [("name", .str d.name), ("kind", .str (declKind d)), ("varargs", .bool d.ty.varargs),
         ("callback", .bool (callback d)),
         ("attrs", attrs (fnAttrNames d.attrs)), ("ret_attrs", attrs (paramAttrNames d.retAttrs)),
         ("param_attrs", .arr (d.paramAttrs.map (attrs ∘ paramAttrNames)))]
      let globals := (m.globals.toList.filter (·.init.isNone)).map fun g => JVal.obj
        [("name", .str g.name), ("size", .num g.ty.allocSize), ("align", .num g.blockAlign),
         ("constant", .bool g.isConst), ("library_data", .bool (StdLib.dataNames.contains g.name))]
      let cCalls : List (String × Libc.Fn × Option (List Char)) := (rawCalls rm).filterMap
        fun (n, c) => do
          let d ← m.decls.find? (·.name == Elab.nameStr n)
          let f ← d.builtin?
          let convs := if f == .printf then c.args.head?.bind (constString? rm) |>.map printfConvs
            else none
          guard !(cAssumptions f convs).isEmpty
          return (d.name, f, convs)
      -- A built-in whose address is taken may be called with any arguments: its labels as for a
      -- format that is not a constant (`printf`'s through a function pointer).
      let taken := Elab.addressUses rm
      let cCalls := cCalls ++ (m.decls.toList.filterMap fun d => do
        let f ← d.builtin?
        guard (taken.contains (.named d.name) && !(cAssumptions f none).isEmpty)
        return (d.name, f, none))
      let jumps := jumpCalls m
      let used := (cCalls.flatMap fun (_, f, cv) => cAssumptions f cv).eraseDups
      let usedJ := (jumps.flatMap (·.2)).eraseDups
      let vols := volatileAccesses m
      let ext := externalThreadStarters m
      -- The module-level environment labels (`envNotes`).
      let envExt := m.decls.any (declKind · == "environment")
      let runtimeCalls := m.decls.any fun d => (Eh.Fn.ofDecl? d).isSome
      let replacements := m.funcs.any fun f => StdLib.cxxReplaceable f.name
      let libcRepl := Elab.libcReplacements rm m
      let builtins := m.decls.any (·.builtin?.isSome)
      let envLabels := ["stack-size"] ++
        (if usesFpEnv rm m then ["fp-default-env"] else []) ++
        (if runtimeCalls then ["cxx-runtime-effects"] else []) ++
        (if replacements then ["cxx-replacement"] else []) ++
        (if libcRepl.isEmpty then [] else ["libc-replacement"]) ++
        (if builtins then ["errno-on-failure-only"] else []) ++
        (if outputOffMain m then ["output-off-main-thread"] else []) ++
        (if declaresSyncObjects m then ["sync-zero-initialiser"] else [])
      -- Global definitions without `align`: the alignment the semantics gives them (LLVM's
      -- preferred one, `Global.blockAlign`), where LangRef leaves it to the target.
      let defaultAligned := (m.globals.toList.filter fun g => g.init.isSome && g.align.isNone).map
        fun g => JVal.obj [("name", .str g.name), ("align", .num g.blockAlign)]
      -- Definitions under a C library name (`StdLib.isCName`, the names the generator tags as a C
      -- library's) that LLVM does not recognise and writes no call to (those it may are rejected,
      -- `Elab.checkLibcDefinitions`, `Elab.checkLibcEmitted`): their body runs. Those under
      -- `libc-replacement` are listed apart (`libcRepl`).
      let libcDefs := (m.funcs.toList.filter fun f =>
        StdLib.isCName f.name && !libcRepl.contains f.name).map (.str ·.name)
      let unrec := libraryLinkedUses rm m
      let variants := Elab.zeroedVariants rm
      .obj (raw ++ [("verdict", .str (if vols.isEmpty then "ok" else "volatile")),
        ("functions", .arr fns), ("globals", .arr globals),
        ("c_calls", .arr ((cCalls.map fun (n, f, cv) => .obj
          [("callee", .str n), ("format_conversions", optStr (cv.map String.ofList)),
           ("assumptions", .arr ((cAssumptions f cv).map .str))]) ++
          jumps.map fun (n, ks) => .obj
            [("callee", .str n), ("format_conversions", .null),
             ("assumptions", .arr (ks.map .str))])),
        ("c_assumptions", .obj ((cAssumptionNotes.filter (used.contains ·.1) ++
          jumpAssumptionNotes.filter (usedJ.contains ·.1)) |>.map fun (k, v) => (k, .str v))),
        ("volatile_accesses", .arr (vols.map fun (f, k) =>
          .obj [("function", .str f), ("access", .str k)])),
        ("volatile_note", if vols.isEmpty then .null else .str volatileNote),
        ("external_threads", .arr (ext.map .str)),
        ("env_assumptions", .obj ((if ext.isEmpty then [] else
          [("external-threads", .str externalThreadsNote)]) ++
          (envNotes.filter (envLabels.contains ·.1) |>.map fun (k, v) => (k, .str v)) ++
          (if unrec.isEmpty then [] else [("library-linked", .str libraryLinkedNote)]) ++
          (if variants.isEmpty then [] else
            [("alloc-variant-zeroed", .str (allocVariantZeroedNote variants))]) ++
          (if envExt then [("no-nonlocal-jump", .str noNonlocalJumpNote)] else []) ++
          ((Elab.Asm.templateNotes rm).map fun (k, v) => (k, .str v)) ++
          (m.envCutNotes.map fun (k, v) => (k, .str v)))),
        ("library_linked_uses", .arr (unrec.map fun (f, n, why) => .obj
          [("function", .str f), ("callee", .str n), ("reason", .str why)])),
        ("global_alignment", .arr defaultAligned),
        ("libc_definitions", .arr libcDefs),
        ("libc_replacements", .arr (libcRepl.map .str)),
        ("alias_table", match Elab.elabModuleAA rm eo with
          | .ok (m', T) => aliasTableJ m' T
          | .error e => .obj [("error", .str e)]),
        ("notes", .obj [
          ("alias_metadata_dropped", .str "the module has alias metadata, which the verified \
            module drops (Frontend.strip, --emit-verified), as the relaxed run (--relaxed) does: a \
            proof about the module without it holds for a binary built from the verified module, \
            not from this one. The default run judges the access tags: UB where every reading \
            agrees, and the kinds alias_table.unjudged counts answer unsupported when they run"),
          ("address_bound", .str "blocks lie below this address (Target.layout): the process's \
            addresses are assumed to lie below it (x86-64 Linux's user space under four-level \
            paging, the default)"),
          ("global_alignment", .str "a global definition without align is placed at LLVM's \
            preferred alignment of its type (Global.blockAlign), where LangRef leaves it to the \
            target (LangRef c46feed:887-890)"),
          ("libc_definitions", .str "definitions under a C library name (glibc's, musl's, or a \
            C, POSIX, glibc or Linux family's: StdLib.isCName) run their body: LLVM recognises no \
            call to them as the library function's (TargetLibraryInfo does not know the name or \
            the prototype, or no call is recognised), so LangRef's library rule gives them none of \
            its UB (LangRef c46feed:14373-14377), and LLVM writes no call to them; a definition \
            LLVM may recognise or call is rejected by the front end (Elab.checkLibcDefinitions, \
            Elab.checkLibcEmitted), but for those under libc_replacements"),
          ("libc_replacements", .str "the definition of malloc that a swap for the C library's \
            calloc may reach (Elab.mallocSwapLive), the module's own strdup and strndup that a \
            call LLVM recognises may reach (Elab.strdupRecognised), and definitions of other C library functions \
            LLVM may write calls to (Elab.libcEmitted), whose calls LLVM may write: their body \
            runs, under the assumption libc-replacement that it behaves as the C library's \
            function (Elab.libcReplacements)")])])

/-! ## The command line -/

/-- What to run. -/
inductive Mode where
  /-- The zero oracle. -/
  | det
  /-- Seed `n` (`seedOrc`, `Prepared.runSeed`). -/
  | seed (n : Nat)
  /-- The zero oracle and seeds `1..k`, as one `det` record with `outcomes`. -/
  | outcomes (k : Nat)
  /-- Internal answers zero, environment answers of seed `n` (`envSeedAnswers`). -/
  | envSeed (n : Nat)
  /-- A threaded module under the schedule of seed `n` (`POrc.ofSeed`); `det` without threads. -/
  | sched (n : Nat)
  /-- The replay of the answers `int` (internal) and `env` (environment), each in order, zero past
  its end (`Orc.ofList`); in a threaded module, the main thread's (`porcList`). -/
  | list (int env : List Nat)
  /-- Sparse failures: fail seed `n` at rate `k` (`failAnswers`). -/
  | fail (n k : Nat)
  /-- Layout variation: layout seed `n` (`layoutAnswers`). -/
  | layout (n : Nat)

/-- The `mode` field of the records of a mode. -/
def Mode.name : Mode → String
  | .seed n => s!"oseed:{n}"
  | .envSeed n => s!"eseed:{n}"
  | .sched n => s!"sched:{n}"
  | .list .. => "list"
  | .fail n k => if k = failRate then s!"fseed:{n}" else s!"fseed:{n}:{k}"
  | .layout n => s!"lseed:{n}"
  | .det | .outcomes _ => "det"

/-- **The oracle of a mode** for a module without threads, fixed before the run (module docstring,
*The seeded oracles*); `--outcomes` runs `det`'s, then the seeds'. -/
def Mode.orc : Mode → Orc
  | .seed n => seedOrc n
  | .envSeed n => { Orc.zero with env := envSeedAnswers n }
  | .list int env => Orc.ofList int env
  | .fail n k => { Orc.zero with int := failAnswers k n }
  | .layout n => { Orc.zero with int := layoutAnswers n }
  | .det | .sched _ | .outcomes _ => Orc.zero

/-- **The pool oracle of a mode** for a threaded module (module docstring, *Threaded modules*), or
`none` when the mode is `unsupported` there (`--env-seed`); `--outcomes` runs `det`'s, then the
seeds'. -/
def Mode.porc : Mode → Option Concurrency.POrc
  | .seed n => some (porcSeeded seedAnswers n)
  | .list int env => some (porcList int env)
  | .fail n k => some (porcSeeded (failAnswers k) n)
  | .layout n => some (porcSeeded layoutAnswers n)
  | .sched n => some (Concurrency.POrc.ofSeed n)
  | .det | .outcomes _ => some (Concurrency.POrc.ofSeed 0)
  | .envSeed _ => none

/-- **Run one file, relaxed** (`--relaxed`; module docstring, *The relaxed run*). Under
`--outcomes`, no seed runs after a `det` run that exhausted its fuel: each would cost as much, and
`compare.py` judges a `timeout` of ours inconclusive whatever the sample. -/
def runFile (fuel : Nat) (file : String) (src : ByteArray) (mode : Mode := .det)
    (eo : Elab.Options := {}) (fp : FpCfg := {}) (ro : RaceOpts := {})
    (heapLimit : Option Nat := none) (signedChar : Bool := false)
    (osStart : Option (List Nat) := none) (osSource : OsSource := .oracle) : Record :=
  match prepare fuel file src eo fp heapLimit (signedChar := signedChar) (osStart := osStart)
    (osSource := osSource), mode with
  | .error r, .outcomes _ => { r with outcomes := some (group [r]) }
  | .error r, mode => { r with mode := mode.name }
  | .ok p, mode =>
    if p.m.threaded then runThreaded p mode
    else let r := runSeq p mode; { r with extra := seqRaceFields ro r }
where
  /-- A threaded module (module docstring, *Threaded modules*), with the fields of `--races` and
  `--race-rule` (*Races*) for the runs made, each at its pool oracle. -/
  runThreaded (p : Prepared) : Mode → Record
    | .outcomes k =>
      let po₀ := Concurrency.POrc.ofSeed 0
      let det := p.runPool po₀ "det"
      let seeds := if det.outOfFuel then [] else
        (List.range k).map fun i =>
          let po := porcSeeded seedAnswers (i + 1)
          (po, (p.runPool po s!"oseed:{i + 1}").record)
      { det.record with outcomes := some (group (det.record :: seeds.map (·.2))),
                        extra := p.raceFields ro ((po₀, det.record) :: seeds) }
    | mode =>
      match mode.porc with
      | some po =>
        let r := (p.runPool po mode.name).record
        { r with extra := p.raceFields ro [(po, r)] }
      | none => { file := p.file, mode := mode.name, verdict := "unsupported",
                  detail := some "an environment seed of a threaded module" }
  /-- A module without threads. -/
  runSeq (p : Prepared) : Mode → Record
    | .outcomes k =>
      let det := p.run Orc.zero "det"
      let seeds := if det.outOfFuel then [] else (List.range k).map fun i => p.runSeed (i + 1)
      { det.record with outcomes := some (group (det.record :: seeds)) }
    | mode => (p.run mode.orc mode.name).record

/-! ## The default run: exact

The run under `SemCfg.exact` with the alias judgement (module docstring, *The default run: exact*;
`--exact` names it, `--relaxed` replaces it with `runFile`'s): the tap of
a run composes `Tally`'s with the alias tap (`AATap`, `IR/AliasMd/Tiers.lean`), both reading
summaries taken before each step (`runP`), so that the step holds the only reference to the
configuration. -/

/-- What the exact run's tap reads of a configuration: `Tally`'s summary, and the alias step
(`AAStep.of`, the table read from its index `ix`; with `AATable.index`, its record is the
judgement's `AARec.of`, `AAStep.of_record`). -/
def exactSummary (ix : Std.HashMap StmtPos AAMd) (m : Module) (o : Orc) (x : MCfg) :
    (Bool × Nat × Nat) × AAStep :=
  (Tally.summary x, haveI : Who := Who.main; AAStep.of ix m o x)

/-- The exact run's tap: `Tally`'s and the alias tap, side by side. -/
def exactTap (T : AATable) (t : Tally × AATap) (p : (Bool × Nat × Nat) × AAStep)
    (l : List Event) : Tally × AATap :=
  (t.1.tapP p.1 l, t.2.push T p.2 l)

/-- `runP` with `exactTap`, from the empty tally and alias state, the table read from the index
`ix`. Not inlined, so that its caller builds the index once, before the run. -/
@[noinline] def runExactIx (cfg : SemCfg) (m : Module) (T : AATable)
    (ix : Std.HashMap StmtPos AAMd) (setup : M CallTarget) (o : Orc) (fuel : Nat) :
    FVM.Exec.Halt Event MCfg MEnd × (Tally × AATap) :=
  runP cfg m setup o (exactSummary ix m o) (exactTap T) fuel ({}, {})

/-- **The exact run**: `runP` with `exactTap`, from the empty tally and alias state, the
table read from its index (`AATable.index`), built once. -/
def runExactP (cfg : SemCfg) (m : Module) (T : AATable) (setup : M CallTarget) (o : Orc)
    (fuel : Nat) : FVM.Exec.Halt Event MCfg MEnd × (Tally × AATap) :=
  let ix := T.index
  runExactIx cfg m T ix setup o fuel

/-- **The exact run's adequacy on a finished run**, at every oracle: the run is the reference run
(`Exec.run_done`), and the alias tap counts no violation exactly when the judgement of that run
holds (`AATap.loopP_done`), from the call the setup returns, above the start frame, with the empty
history. -/
theorem runExactP_done (cfg : SemCfg) (m : Module) (T : AATable) (setup : M CallTarget) (o : Orc)
    (fuel : Nat) {l : List Event} {c : CallTarget} {s : St}
    (hs : setup.run o St.init = .ret l (.ok c, s)) {out : Array Event} {y : MEnd}
    {t : Tally × AATap} (h : runExactP cfg m T setup o fuel = (.done out y, t)) :
    haveI : Who := Who.main
    (runSetup cfg m setup).run o St.init = .ret out.toList y ∧
      (t.2.cur.judge.violCount = 0 ↔ AAOkFrom cfg m T o (.call c rootStack, s) {}) := by
  letI : Who := Who.main
  refine ⟨Exec.run_done cfg m setup o
    (fun t x l => exactTap T t (exactSummary T.index m o x) l) fuel ({}, {}) t out y ?_, ?_⟩
  · rw [run_eq_runP cfg m setup o (exactSummary T.index m o) (exactTap T)]; exact h
  · unfold runExactP runExactIx runP at h
    rw [hs] at h
    exact AATap.loopP_done (machineT cfg m o)
      (fun x => congrFun (machineStep_eq_toTStep cfg m o).symm x) (exactSummary T.index m o) (·.2)
      (AAStep.of_record T m o) (exactTap T) (·.2) (fun _ _ _ => rfl) fuel _ ({}, {})
      AAJ.rep_empty h

/-- **A violation the exact run counts on a run cut by its fuel refutes the judgement of the run**
(`AATap.loopP_outOfFuel`), at every oracle. -/
theorem runExactP_outOfFuel (cfg : SemCfg) (m : Module) (T : AATable) (setup : M CallTarget)
    (o : Orc) (fuel : Nat) {l : List Event} {c : CallTarget} {s : St}
    (hs : setup.run o St.init = .ret l (.ok c, s)) {out : Array Event} {x : MCfg}
    {t : Tally × AATap} (h : runExactP cfg m T setup o fuel = (.outOfFuel out x, t))
    (hv : (t.2.settle T).judge.violCount ≠ 0) :
    haveI : Who := Who.main
    ¬ AAOkFrom cfg m T o (.call c rootStack, s) {} := by
  letI : Who := Who.main
  unfold runExactP runExactIx runP at h
  rw [hs] at h
  exact AATap.loopP_outOfFuel (machineT cfg m o)
    (fun x => congrFun (machineStep_eq_toTStep cfg m o).symm x) (exactSummary T.index m o) (·.2)
    (AAStep.of_record T m o) (exactTap T) (·.2) (fun _ _ _ => rfl) fuel _ ({}, {}) AAJ.rep_empty h
    hv

/-- `Sjlj.runPJ` with `exactTap`, the summary read off the configuration without its jump states
(`Sjlj.cfgProj`), from the empty tally and alias state. Not inlined, as `runExactIx`. -/
@[noinline] def runExactIxJ (cfg : SemCfg) (m : Module) (T : AATable)
    (ix : Std.HashMap StmtPos AAMd) (setup : M CallTarget) (o : Orc) (fuel : Nat) :
    FVM.Exec.Halt Event (Sjlj.MCfgJ Sjlj.Watch) Sjlj.MEndJ × (Tally × AATap) :=
  Sjlj.runPJ cfg m setup o (fun x => exactSummary ix m o (Sjlj.cfgProj x)) (exactTap T) fuel
    ({}, {})

/-- **The exact run of a module that jumps** (`runExactP` on the jump machine), the table read from
its index, built once. -/
def runExactPJ (cfg : SemCfg) (m : Module) (T : AATable) (setup : M CallTarget) (o : Orc)
    (fuel : Nat) : FVM.Exec.Halt Event (Sjlj.MCfgJ Sjlj.Watch) Sjlj.MEndJ × (Tally × AATap) :=
  let ix := T.index
  runExactIxJ cfg m T ix setup o fuel

/-- **The exact run's adequacy on a finished run of a module that jumps** (`runExactP_done`): the
run is the reference run of the jump semantics (`Sjlj.ExecJ.run_done`), and the alias tap counts no
violation exactly when the judgement of that run over the jump machine holds
(`Sjlj.AATap.loopPJ_done`). -/
theorem runExactPJ_done (cfg : SemCfg) (m : Module) (T : AATable) (setup : M CallTarget) (o : Orc)
    (fuel : Nat) {l : List Event} {c : CallTarget} {s : St}
    (hs : setup.run o St.init = .ret l (.ok c, s)) {out : Array Event} {y : Sjlj.MEndJ}
    {t : Tally × AATap} (h : runExactPJ cfg m T setup o fuel = (.done out y, t)) :
    haveI : Who := Who.main
    (Sjlj.runSetupJ cfg m setup).run o St.init = .ret out.toList y ∧
      (t.2.cur.judge.violCount = 0 ↔
        Sjlj.AAOkFromJ cfg m (Sjlj.bodies m) T o (.call c Sjlj.rootStackJ, s) {}) := by
  letI : Who := Who.main
  refine ⟨Sjlj.ExecJ.run_done cfg m setup o
    (fun t x l => exactTap T t (exactSummary T.index m o (Sjlj.cfgProj x)) l) fuel ({}, {}) t out y
    ?_, ?_⟩
  · rw [Sjlj.runJ_eq_runPJ cfg m setup o (fun x => exactSummary T.index m o (Sjlj.cfgProj x))
      (exactTap T)]
    exact h
  · unfold runExactPJ runExactIxJ Sjlj.runPJ at h
    rw [hs] at h
    exact Sjlj.AATap.loopPJ_done (Sjlj.machineTJ cfg m o)
      (fun x => congrFun (Sjlj.machineStep_eq_toTStepJ cfg m o).symm x)
      (fun x => exactSummary T.index m o (Sjlj.cfgProj x)) (·.2)
      (fun x => AAStep.of_record T m o (Sjlj.cfgProj x)) (exactTap T) (·.2) (fun _ _ _ => rfl)
      fuel _ ({}, {}) AAJ.rep_empty h

/-- **A violation the exact run of a module that jumps counts on a run cut by its fuel refutes the
judgement of the run** (`runExactP_outOfFuel`, `Sjlj.AATap.loopPJ_outOfFuel`). -/
theorem runExactPJ_outOfFuel (cfg : SemCfg) (m : Module) (T : AATable) (setup : M CallTarget)
    (o : Orc) (fuel : Nat) {l : List Event} {c : CallTarget} {s : St}
    (hs : setup.run o St.init = .ret l (.ok c, s)) {out : Array Event}
    {x : Sjlj.MCfgJ Sjlj.Watch} {t : Tally × AATap}
    (h : runExactPJ cfg m T setup o fuel = (.outOfFuel out x, t))
    (hv : (t.2.settle T).judge.violCount ≠ 0) :
    haveI : Who := Who.main
    ¬ Sjlj.AAOkFromJ cfg m (Sjlj.bodies m) T o (.call c Sjlj.rootStackJ, s) {} := by
  letI : Who := Who.main
  unfold runExactPJ runExactIxJ Sjlj.runPJ at h
  rw [hs] at h
  exact Sjlj.AATap.loopPJ_outOfFuel (Sjlj.machineTJ cfg m o)
    (fun x => congrFun (Sjlj.machineStep_eq_toTStepJ cfg m o).symm x)
    (fun x => exactSummary T.index m o (Sjlj.cfgProj x)) (·.2)
    (fun x => AAStep.of_record T m o (Sjlj.cfgProj x)) (exactTap T) (·.2) (fun _ _ _ => rfl)
    fuel _ ({}, {}) AAJ.rep_empty h hv

/-- A statement's position, by its function's name. -/
def posJ (m : Module) (p : StmtPos) : JVal :=
  .obj [("function", .str ((m.funcs[p.1]?.map (·.name)).getD s!"#{p.1}")),
        ("block", .num p.2.1), ("index", .num p.2.2)]

/-- An access tag, by its node. -/
def tagJ : TagRef → JVal
  | .tag n => .str s!"!{n}"
  | .unknown n => .str s!"!{n} (unknown)"

def relName : TagRel → String
  | .alias => "alias"
  | .noalias => "noalias"
  | .undecided => "undecided"

def trigName : AATrig → String
  | .kind (.tbaaStruct true) => "tbaa.struct-gaps"
  | .kind (.tbaaStruct false) => "tbaa.struct"
  | .kind .scoped => "scoped"
  | .kind .accessGroup => "access.group"
  | .kind .constTag => "constant"
  | .kind .callTag => "call"
  | .unresolved => "unresolved"

def tierName : AATier → String
  | .ub => "ub"
  | .pending => "pending"
  | .terminal => "terminal"

/-- A violation as `alias` lists it. -/
def foundJ (m : Module) (f : AAFound) : JVal :=
  .obj <| [("tier", .str (tierName f.tier)), ("at", posJ m f.viol.pos)] ++
    (match f.viol.what with
      | .pair b off u t r =>
        [("kind", .str "pair"), ("block", .num b), ("offset", .num off), ("earlier", tagJ u),
         ("later", tagJ t), ("relation", .str (relName r))]
      | .trig tr => [("kind", .str "trigger"), ("trigger", .str (trigName tr))]) ++
    (match f.lastAt with
      | some q => [("last_write", posJ m q)]
      | none => []) ++
    (if f.why.isEmpty then [] else [("reason", .str f.why)])

/-- **The record's `alias` object** (module docstring, *The default run: exact*), from the alias
state `a` of a run that covered the whole run (`complete`) or a prefix of it. -/
def aliasJ (m : Module) (T : AATable) (a : AAInterp) (complete : Bool) : JVal :=
  let c := a.cls
  let verdict := if c.ub?.isSome then "ub" else if c.term?.isSome then "terminal"
    else if c.first?.isSome then "pending" else "none"
  .obj [("judged", .num T.stmts.length), ("verdict", .str verdict),
        ("first", (c.first?.map (foundJ m)).getD .null),
        ("ub", (c.ub?.map (foundJ m)).getD .null),
        ("pending", .arr (c.pending.map (foundJ m))), ("pending_count", .num c.pendCount),
        ("violations", .num a.judge.violCount), ("complete", .bool complete)]

/-- The `alias` object of a run with no statement to judge. -/
def aliasNoneJ (judged : Nat) : JVal :=
  .obj [("judged", .num judged), ("verdict", .str "none"), ("first", .null), ("ub", .null),
        ("pending", .arr []), ("pending_count", .num 0), ("violations", .num 0),
        ("complete", .bool true)]

/-- The message of a UB pair: a load and the last write it reads, or two accesses. -/
def foundUbMessage (f : AAFound) : String :=
  match f.viol.what with
  | .pair b off u t _ =>
    let tag : TagRef → String
      | .tag n => s!"!{n}"
      | .unknown n => s!"!{n}"
    if f.lastAt.isSome then
      s!"tbaa: a load (tag {tag t}) reads byte {off} of block {b}, whose last write is a store \
        with a noalias tag ({tag u}) (LangRef c46feed:7594-7600)"
    else
      s!"tbaa: an access (tag {tag t}) to byte {off} of block {b}, which an earlier access with a \
        noalias tag ({tag u}) accessed (LangRef c46feed:7598-7600)"
  | .trig _ => "tbaa"

/-- **The verdict of the exact run** (module docstring, *The default run: exact*): the base record
`base` of the run, its alias state `c`, `stdoutAt n` and `ioAt n`, the standard output and the other
output and input after `n` events of the run. A UB pair is UB, with the output and input up to its
step; else a base UB, crash or `unsupported`
stands, also after a terminal violation (the run went on, as after a pending one); else a terminal
or pending violation makes the run `unsupported`; else the base record. -/
def exactVerdict (base : Record) (c : AACls) (stdoutAt : Nat → String) (ioAt : Nat → Io) :
    Record :=
  match c.ub? with
  | some f =>
    { base with verdict := "ub", value := .null, stdout := stdoutAt f.nEv, io := ioAt f.nEv,
                ubMessage := some (foundUbMessage f), detail := none }
  | none =>
    if base.verdict == "ub" || base.verdict == "crash" || base.verdict == "unsupported" then base
    else match c.term?.orElse fun _ => c.first? with
      | some f =>
        { base with verdict := "unsupported", value := .null, ubMessage := none,
                    detail := some s!"alias metadata: {f.why} (the run ended {base.verdict})" }
      | none => base

/-- **The exact run at oracle `o`** (`runExactP`; a finished one is the reference run at
`o` and its alias count the judgement of the run, `runExactP_done`), recorded with `mode`: the
record of `Prepared.run` (the same base outcome, `mustprogress` search and choice counts), its
verdict combined with the alias tiers (`exactVerdict`), and the `alias` object. A finished run's
state leaves out its last step, which ended the run; a run cut by its fuel or stuck keeps its
last step, which completed. -/
def Prepared.runExact (p : Prepared) (T : AATable) (o : Orc) (mode : String) : Ran × JVal :=
  let o := withStart p.start o
  let file := p.file
  let out (evs : Array Event) := decodeOut (Exec.stdout evs)
  let jumps := p.m.usesJumps
  let (h, (t, a)) := if jumps then
      let (h, ta) := runExactPJ p.opts.cfg p.m T p.setup o p.opts.fuel
      (Sjlj.haltOf h, ta)
    else runExactP p.opts.cfg p.m T p.setup o p.opts.fuel
  let (r, last, ai, complete) : Record × Option St × AAInterp × Bool := match h with
    | .done evs y => (endRecord file p.ret (out evs) y, some y.2, a.cur, true)
    | .outOfFuel evs x =>
      let r : Record := match if jumps then none else Exec.mpAfter p.opts.cfg p.m o mpFuel h with
        | some (lead, len) =>
          { file, verdict := "ub", stdout := out evs,
            ubMessage := some "mustprogress: a silent cycle in a mustprogress activation",
            detail := some s!"fuel ({p.opts.fuel} steps) exhausted; silent cycle of {len} steps after {lead} more" }
        | none =>
          match if jumps then none else mpUndecided p.opts.cfg p.m o h with
          | some (lead, len) =>
            { file, verdict := "unsupported", stdout := out evs,
              detail := some s!"mustprogress: a silent cycle of {len} steps after {lead} more that \
                the readings do not decide (its only steps that may count as progress are atomic \
                accesses or fences not every reading counts, or it stays in a loop whose latches \
                disagree on its loop identifier); fuel ({p.opts.fuel} steps) exhausted" }
          | none =>
            { file, verdict := "timeout", stdout := out evs,
              detail := some s!"fuel ({p.opts.fuel} steps) exhausted" }
      (r, some x.2, a.settle T, false)
    | .stuck evs =>
      ({ file, verdict := "crash", stdout := out evs, detail := some "a machine step diverged" },
       none, a.settle T, false)
  let evs := haltEvents h
  -- The tap counts the events of the loop; the setup's come before them.
  let before := evs.size - a.nEv
  let stdoutAt (n : Nat) : String := out (evs.extract 0 (before + n))
  let ioAt (n : Nat) : Io := ioOf (evs.extract 0 (before + n))
  let t := last.map t.close
  let base : Record := { r with mode, choices := do (← t).choices (← last), io := ioOf evs }
  ({ record := exactVerdict base ai.cls stdoutAt ioAt, tally := t,
     outOfFuel := h matches .outOfFuel .. },
   aliasJ p.m T ai complete)

/-- **Run one file, the default run** (module docstring, *The default run: exact*). A module
without a statement to judge runs as `runFile` does at the exact configuration; a threaded module
with one is
`unsupported` (its threads are not judged yet). The `alias` object comes before the fields of
`--races` and `--race-rule`. -/
def runFileExact (fuel : Nat) (file : String) (src : ByteArray) (mode : Mode := .det)
    (eo : Elab.Options := {}) (fp : FpCfg := {}) (ro : RaceOpts := {})
    (heapLimit : Option Nat := none) (signedChar : Bool := false)
    (osStart : Option (List Nat) := none) (osSource : OsSource := .oracle) : Record :=
  match prepare fuel file src eo fp heapLimit (exact := true) signedChar osStart osSource,
    mode with
  | .error r, .outcomes _ => { r with outcomes := some (group [r]) }
  | .error r, mode => { r with mode := mode.name }
  | .ok p, mode =>
    let T := p.table
    if p.m.threaded then
      if T.noTags then
        let r := runFile.runThreaded ro p mode
        { r with extra := ("alias", aliasNoneJ 0) :: r.extra }
      else
        { file := p.file, mode := mode.name, verdict := "unsupported",
          detail := some s!"alias metadata on {T.stmts.length} statements of a threaded module: \
            the threads' accesses are not judged yet (--relaxed runs it, the metadata dropped)",
          extra := [("alias", .obj [("judged", .num T.stmts.length), ("verdict", .str "module"),
                                    ("complete", .bool false)])] }
    else
      let r := runSeq p T mode
      { r with extra := r.extra ++ seqRaceFields ro r }
where
  /-- One run, at oracle `o`, recorded with `mode`, with its `alias` object. -/
  one (p : Prepared) (T : AATable) (o : Orc) (mode : String) : Ran :=
    if T.noTags then
      let r := p.run o mode
      { r with record := { r.record with extra := [("alias", aliasNoneJ 0)] } }
    else
      let (r, aj) := p.runExact T o mode
      { r with record := { r.record with extra := [("alias", aj)] } }
  /-- A module without threads. -/
  runSeq (p : Prepared) (T : AATable) : Mode → Record
    | .outcomes k =>
      let det := one p T Orc.zero "det"
      let seeds := if det.outOfFuel then [] else
        (List.range k).map fun i => (one p T (seedOrc (i + 1)) s!"oseed:{i + 1}").record
      { det.record with outcomes := some (group (det.record :: seeds)) }
    | mode => (one p T mode.orc mode.name).record

/-- **A GPU launch, the default run**: a module whose kernel has a statement to judge is
`unsupported` (its threads are not judged yet); otherwise `runLaunchFile` at the exact
configuration. -/
def runLaunchExact (fuel : Nat) (file : String) (src : ByteArray) (spec : LaunchSpec) (n : Nat)
    (mode : String) (eo : Elab.Options := {}) (fp : FpCfg := {}) (ro : RaceOpts := {})
    (heapLimit : Option Nat := none) : Record :=
  let table := do
    let raw ← parseModuleBytes src
    let (_, T) ← Elab.elabModuleAA raw eo
    return T
  match table with
  | .ok T =>
    if T.noTags then
      let r := runLaunchFile fuel file src spec n mode eo fp ro heapLimit (exact := true)
      { r with extra := ("alias", aliasNoneJ 0) :: r.extra }
    else
      { file, mode, verdict := "unsupported",
        detail := some s!"alias metadata on {T.stmts.length} statements of a launched module: \
          the threads' accesses are not judged yet (--relaxed runs it, the metadata dropped)",
        extra := [("alias", .obj [("judged", .num T.stmts.length), ("verdict", .str "module"),
                                  ("complete", .bool false)])] }
  -- The launch's own pipeline reports the stage that rejects the file.
  | .error _ => runLaunchFile fuel file src spec n mode eo fp ro heapLimit (exact := true)

/-- What the command line asks for besides running `main`. -/
inductive Action where
  /-- Run each file's `main` (the default). -/
  | run
  /-- `--emit-verified OUT`: write the verified module of the one file to `OUT`. -/
  | emit (out : String)
  /-- `--assumptions`: the assumptions report of each file. -/
  | assumptions
  /-- `--help`: print the options (`usage`). -/
  | help

/-! ## The OS start of `--os-config` -/

/-- A start descriptor's mode as `--os-config` spells it. -/
def osModeOf? : String → Option FVM.OS.AccessMode
  | "read" => some .read
  | "write" => some .write
  | "read-write" => some .readWrite
  | _ => none

/-- A number in octal digits. -/
def octal? (s : String) : Option Nat :=
  if s.isEmpty then none else
    s.foldl (fun acc ch => acc.bind fun a =>
      if '0' ≤ ch ∧ ch ≤ '7' then some (8 * a + (ch.toNat - '0'.toNat)) else none) (some 0)

/-- **The start `--os-config` gives** (module docstring, *The OS start*): its text's lines `KEY
VALUE` over the zero oracle's start, each key at most once in effect (the last wins); an unknown
key, a mode other than `read`, `write`, `read-write`, a process id of zero or a mask of more than
nine bits is an error. -/
def parseOsConfig (text : String) : Except String Sys.StartConfig :=
  (text.splitOn "\n").foldlM (init := {}) fun g line => do
    let ws := (((line.splitOn "#").headD "").split Char.isWhitespace).toList.map (·.toString)
      |>.filter (· ≠ "")
    let num (k v : String) : Except String Nat :=
      match v.toNat? with
      | some n => .ok n
      | none => .error s!"{k}: not a decimal number: {v}"
    let mode (k v : String) : Except String FVM.OS.AccessMode :=
      match osModeOf? v with
      | some m => .ok m
      | none => .error s!"{k}: read, write or read-write, not {v}"
    let umask (v : String) : Except String Nat :=
      match octal? v with
      | some n => if n < 512 then .ok n else .error s!"umask: at most 777 in octal, not {v}"
      | none => .error s!"umask: not an octal number: {v}"
    match ws with
    | [] => pure g
    | [k, v] =>
      match k with
      | "stdin" => do pure { g with modes := (← mode k v, g.modes.2) }
      | "stdout" => do pure { g with modes := (g.modes.1, ← mode k v, g.modes.2.2) }
      | "stderr" => do pure { g with modes := (g.modes.1, g.modes.2.1, ← mode k v) }
      | "pid" => do
        let n ← num k v
        if n = 0 then throw "pid: a positive number, not 0"
        pure { g with pid := n }
      | "ppid" => do pure { g with ppid := ← num k v }
      | "cwd" => do pure { g with workingDirectory := ← num k v }
      | "uid" => do pure { g with uid := ← num k v }
      | "gid" => do pure { g with gid := ← num k v }
      | "umask" => do pure { g with umask := ← umask v }
      | _ => throw s!"not a setting: {k}"
    | _ => throw s!"not a setting KEY VALUE: {line}"

/-- The start's answers of the file `f` of `--os-config` (`parseOsConfig`). -/
def readOsConfig (f : String) : IO (Except String (List Nat)) := do
  try
    let text ← IO.FS.readFile f
    return (parseOsConfig text).map (·.answers)
  catch e => return .error (toString e)

/-! ## A recorded run of `--os-replay` -/

/-- **What a record of `--os-replay` gives** (module docstring, *A recorded run*): the start's
answers, from its start line read as `--os-config`'s lines (`parseOsConfig`), and the main
thread's calls in order (`OsSource.replay`). -/
def osReplayOf (text : String) : Except String (List Nat × List Sys.Replay.Entry) := do
  let r ← Sys.Replay.parse text
  let g ← (parseOsConfig ("\n".intercalate (r.start.map fun (k, v) => s!"{k} {v}"))).mapError
    (s!"the start line: {·}")
  return (g.answers, r.entries.filter (·.thread == [0]))

/-- The record of the file `f` of `--os-replay` (`osReplayOf`). -/
def readOsReplay (f : String) : IO (Except String (List Nat × List Sys.Replay.Entry)) := do
  try
    return osReplayOf (← IO.FS.readFile f)
  catch e => return .error (toString e)

/-- The command line. -/
structure Cli where
  fuel : Nat := 10000000
  /-- `--max-mem N`: the heap cap in bytes (`Opts.heapLimit`); none by default. -/
  maxMem : Option Nat := none
  mode : Mode := .det
  /-- The proof modes (`--require-target`, `--require-no-alias-md`); the default elaborates as
  `Frontend.elaborate`. -/
  elabOpts : Elab.Options := {}
  /-- The floating-point configuration (`--nan-default`, `--fp-reads`); the reference one,
  `SemCfg.fp`'s default, when absent. -/
  fp : FpCfg := {}
  action : Action := .run
  /-- `--launch`: run each file's kernel in a GPU launch (`runLaunchFile`) instead of `main`. -/
  launch : Bool := false
  /-- The launch's configuration, kernel, buffers, integer arguments and initialisers. -/
  spec : LaunchSpec := { cfg := default }
  /-- `--races`, `--race-rule`. -/
  races : RaceOpts := {}
  /-- `--fail-rate K`: the rate of `--fail-seed` (`failRate` when absent). -/
  failRate : Option Nat := none
  /-- The default run: the exact configuration with the alias judgement (`runFileExact`,
  `runLaunchExact`); off with `--relaxed` (`runFile`, `runLaunchFile`), on again with `--exact`:
  the last of the two wins. -/
  exact : Bool := true
  /-- `--ctype-signed-char`: the opt-in target fact `ctype-signed-char` (`Opts.ctypeSignedChar`). -/
  ctypeSignedChar : Bool := false
  /-- `--stdin FILE`: the file whose bytes standard input supplies (module docstring, *Output and
  input*). -/
  stdin : Option String := none
  /-- `--os-config FILE`: the file of the OS start (module docstring, *The OS start*). -/
  osConfig : Option String := none
  /-- `--os-replay FILE`: a native run's record (module docstring, *A recorded run*). -/
  osReplay : Option String := none
  /-- Where the OS entries' answers come from, which `main` reads from `stdin` or `osReplay`. -/
  osSource : OsSource := .oracle
  /-- The start's answers `main` reads from `osConfig` (`parseOsConfig`,
  `Sys.StartConfig.answers`). -/
  osStart : Option (List Nat) := none
  files : Array String := #[]

/-- The command line once every argument is read: `--fail-rate K` (`K ≥ 1`) sets the rate of
`--fail-seed`, which it needs. -/
def Cli.finish (c : Cli) : Except String Cli :=
  match c.failRate, c.mode with
  | none, _ => .ok c
  | some 0, _ => .error "--fail-rate: a rate of at least 1"
  | some k, .fail n _ => .ok { c with mode := .fail n k }
  | some _, _ => .error "--fail-rate needs --fail-seed"

/-- **Why `--os-replay` cannot run with the rest of the command line**, if it cannot: the
record's start line is the start, its reads are standard input, it answers the environment's OS
questions, and its calls are the main thread's (module docstring, *A recorded run*). -/
def Cli.replayConflict (c : Cli) : Option String :=
  if c.osReplay.isNone then none
  else if c.osConfig.isSome then
    some "--os-replay: the record's start line is the start, not --os-config"
  else if c.stdin.isSome then some "--os-replay: the record's reads are standard input, not --stdin"
  else if (match c.mode with | .envSeed _ => true | .list _ env => !env.isEmpty | _ => false) then
    some "--os-replay: the record answers the environment, not --env-seed or --env-list"
  else if c.launch then some "--os-replay: the record is a process's, not a GPU launch's"
  else none

/-- What `llvm2lean-run --help` prints. -/
def usage : String := "usage: llvm2lean-run [OPTION...] FILE.ll...
Runs each file's `main` and prints one JSON record per file (scripts/difftest/README.md); the
modes, records and fields are described in Interp.lean's module docstring.

Modes (at most one; default det, the zero oracle):
  --oracle-seed N            oseed:N, the internal answers of seed N
  --env-seed N               eseed:N, the environment answers of seed N (no threads)
  --sched-seed N             sched:N, the schedule of seed N, every thread at the zero oracle
  --fail-seed N              fseed:N, internal answers 1 (failures) at about one position in 16
  --fail-rate K                with --fail-seed: one position in K instead (fseed:N:K)
  --layout-seed N            lseed:N, address-like internal answers that vary the layout
  --outcomes K               det, plus the outcomes of det and seeds 1..K (a sample)
  --oracle-list A,B,...      list: replay these internal answers (the main thread's)
  --env-list A,B,...         list: replay these environment answers (the main thread's)
Each seeded mode runs at a fixed oracle; a threaded module gives each thread its own answers.

Run options:
  --fuel N                   machine (or pool) steps before a timeout (default 10000000)
  --max-mem N                the heap cap, in bytes (none by default)
  --nan-default preferred|propagate, --fp-reads always|several
                             the floating-point configuration
  --ctype-signed-char        the opt-in target fact ctype-signed-char: <ctype.h> takes glibc's
                             extent, -128 to 255, where -128 to -2 are otherwise UB
  --races, --race-rule, --race-rule-rounds N, --race-rule-extension N
                             data races and the race rule, on the runs made (samples)
  --gpu --launch GX[,GY[,GZ]]:BX[,BY[,BZ]][:DYN] [--kernel NAME] [--launch-buf N]
        [--launch-ints A,B,...] [--launch-init zero|written]
                             run a kernel in a GPU launch (det and --sched-seed only)
  --require-target, --require-no-alias-md
                             the elaborator's proof modes
  --relaxed                  the relaxed run, for comparison: the alias metadata dropped
                             unjudged and the relaxed noalias check; without it every run is
                             exact: the noalias check on, and the alias metadata judged (UB
                             where every reading agrees, else unsupported)
  --exact                    the default, exact run (accepted; of --relaxed and --exact, the
                             last one given wins)
  --stdin FILE               the bytes standard input supplies: each read of descriptor 0
                             takes the next min(n, rest) bytes
  --os-config FILE           the OS start: lines KEY VALUE, with stdin, stdout, stderr (read,
                             write or read-write), pid, ppid, cwd, uid, gid, umask (octal), read
                             at the run's first system call
  --os-replay FILE           a native run's system calls (scripts/difftest/osrec/osrec.c)
                             answer and check the run's; a mismatch is unsupported, naming the
                             record's line; excludes --os-config, --stdin, --env-seed, --env-list
                             and --launch

Other actions:
  --emit-verified OUT FILE   write the verified module of FILE to OUT
  --assumptions FILE...      what a proof about each file takes from outside the module
  --help                     this text
"

/-- Parse the command line: `[--fuel N] [--max-mem N] [--oracle-seed N | --env-seed N |
--sched-seed N | --fail-seed N [--fail-rate K] | --layout-seed N | --outcomes K |
[--oracle-list A,B,...] [--env-list A,B,...]] [--nan-default preferred|propagate]
[--fp-reads always|several] [--ctype-signed-char] [--require-target] [--require-no-alias-md] [--gpu]
[--launch GRID:BLOCK[:DYN] [--kernel NAME] [--launch-buf N] [--launch-ints A,B,...]
[--launch-init zero|written]] [--races] [--race-rule] [--race-rule-rounds N]
[--race-rule-extension N] [--relaxed] [--exact] [--stdin FILE] [--emit-verified OUT |
--assumptions] FILE...`, or `--help` (`usage`). `--stdin` names standard input's file, which no run
reads yet (module docstring, *Output and input*). `--nan-default`
orders a NaN result's candidates (`FpCfg.nan`), `--fp-reads` says when a floating-point result
reads the oracle (`FpCfg.reads`); `--ctype-signed-char` turns the opt-in target fact on
(`Opts.ctypeSignedChar`); `--races` and `--race-rule` add the races and the run under the
race rule of the schedules run (module docstring, *Races*: samples, not proofs). `--oracle-list`
and `--env-list` (each non-empty, at most once, together one mode) replay their answers (`list`,
module docstring); `--relaxed` gives the relaxed run (*The relaxed run*) instead of the default,
exact one (*The default run: exact*), and `--exact` the default again (the last of the two wins). -/
def parseArgs (c : Cli) : List String → Except String Cli
  | [] => c.finish
  | "--help" :: _ => .ok { c with action := .help }
  | "--require-target" :: rest => parseArgs { c with elabOpts.requireTarget := true } rest
  | "--require-no-alias-md" :: rest => parseArgs { c with elabOpts.noAliasMd := true } rest
  | "--gpu" :: rest => parseArgs { c with elabOpts.gpu := true } rest
  | "--ctype-signed-char" :: rest => parseArgs { c with ctypeSignedChar := true } rest
  | "--races" :: rest => parseArgs { c with races.races := true } rest
  | "--race-rule" :: rest => parseArgs { c with races.rule := true } rest
  | "--exact" :: rest => parseArgs { c with exact := true } rest
  | "--relaxed" :: rest => parseArgs { c with exact := false } rest
  | "--assumptions" :: rest => do
    unless c.action matches .run do throw "at most one of --emit-verified and --assumptions"
    parseArgs { c with action := .assumptions } rest
  | flag :: n :: rest =>
    let num : Except String Nat := match n.toNat? with
      | some k => .ok k
      | none => .error s!"{flag}: not a number: {n}"
    let once (m : Nat → Mode) : Except String Cli := do
      unless c.mode matches .det do
        throw ("at most one of --oracle-seed, --env-seed, --sched-seed, --fail-seed, " ++
          "--layout-seed and --outcomes")
      return { c with mode := m (← num) }
    let nums : Except String (List Nat) :=
      if n.isEmpty then .error s!"{flag}: an empty list" else
        (n.splitOn ",").mapM fun p => match p.toNat? with
          | some k => .ok k
          | none => .error s!"{flag}: not a number: {p}"
    let listErr := "--oracle-list and --env-list each at most once, with no other oracle mode"
    match flag with
    | "--fuel" => do parseArgs { c with fuel := ← num } rest
    | "--max-mem" => do parseArgs { c with maxMem := some (← num) } rest
    | "--stdin" => do
      if c.stdin.isSome then throw "--stdin at most once"
      parseArgs { c with stdin := some n } rest
    | "--os-config" => do
      if c.osConfig.isSome then throw "--os-config at most once"
      parseArgs { c with osConfig := some n } rest
    | "--os-replay" => do
      if c.osReplay.isSome then throw "--os-replay at most once"
      parseArgs { c with osReplay := some n } rest
    | "--race-rule-rounds" => do parseArgs { c with races.rounds := ← num } rest
    | "--race-rule-extension" => do parseArgs { c with races.extension := ← num } rest
    | "--nan-default" => match n with
      | "preferred" => parseArgs { c with fp.nan := .preferred } rest
      | "propagate" => parseArgs { c with fp.nan := .propagate } rest
      | _ => .error s!"--nan-default: preferred (the default) or propagate, not {n}"
    | "--fp-reads" => match n with
      | "always" => parseArgs { c with fp.reads := .always } rest
      | "several" => parseArgs { c with fp.reads := .several } rest
      | _ => .error s!"--fp-reads: always or several (the default), not {n}"
    | "--oracle-seed" => do parseArgs (← once .seed) rest
    | "--env-seed" => do parseArgs (← once .envSeed) rest
    | "--sched-seed" => do parseArgs (← once .sched) rest
    | "--outcomes" => do parseArgs (← once .outcomes) rest
    | "--fail-seed" => do parseArgs (← once fun n => .fail n failRate) rest
    | "--fail-rate" => do
      if c.failRate.isSome then throw "--fail-rate at most once"
      parseArgs { c with failRate := some (← num) } rest
    | "--layout-seed" => do parseArgs (← once .layout) rest
    | "--oracle-list" => do
      let int ← nums
      match c.mode with
      | .det => parseArgs { c with mode := .list int [] } rest
      | .list [] env => parseArgs { c with mode := .list int env } rest
      | _ => throw listErr
    | "--env-list" => do
      let env ← nums
      match c.mode with
      | .det => parseArgs { c with mode := .list [] env } rest
      | .list int [] => parseArgs { c with mode := .list int env } rest
      | _ => throw listErr
    | "--emit-verified" => do
      unless c.action matches .run do throw "at most one of --emit-verified and --assumptions"
      parseArgs { c with action := .emit n } rest
    | "--launch" => do parseArgs { c with launch := true, spec.cfg := ← parseLaunchCfg n } rest
    | "--kernel" => parseArgs { c with spec.kernel := some n } rest
    | "--launch-buf" => do parseArgs { c with spec.buf := ← num } rest
    | "--launch-ints" => do
      let is ← (n.splitOn ",").mapM fun p => match p.toNat? with
        | some k => .ok k
        | none => .error s!"--launch-ints: not a number: {p}"
      parseArgs { c with spec.ints := is } rest
    | "--launch-init" => match n with
      | "zero" => parseArgs { c with spec.written := false } rest
      | "written" => parseArgs { c with spec.written := true } rest
      | _ => .error s!"--launch-init: zero (the default) or written, not {n}"
    | f => parseArgs { c with files := c.files.push f } (n :: rest)
  | [f] => { c with files := c.files.push f }.finish

/-- **`main`'s run of one file, the default run**: `runFileExact`, or with `--launch`
`runLaunchExact` under `det` and `--sched-seed` (the launch's schedules). -/
def Cli.runExact (cli : Cli) (file : String) (src : ByteArray) : Record :=
  if cli.launch then
    match cli.mode with
    | .det =>
      runLaunchExact cli.fuel file src cli.spec 0 "det" cli.elabOpts cli.fp cli.races cli.maxMem
    | .sched n =>
      runLaunchExact cli.fuel file src cli.spec n s!"sched:{n}" cli.elabOpts cli.fp cli.races
        cli.maxMem
    | m => { file, mode := m.name, verdict := "unsupported",
             detail := some "--launch: only the schedules det and --sched-seed" }
  else runFileExact cli.fuel file src cli.mode cli.elabOpts cli.fp cli.races cli.maxMem
    cli.ctypeSignedChar cli.osStart cli.osSource

end LLVM2Lean.Interp

open LLVM2Lean.Interp in
def main (argv : List String) : IO UInt32 := do
  match parseArgs {} argv with
  | .error e => IO.eprintln e; return 2
  | .ok cli =>
    let out ← IO.getStdout
    if let some why := cli.replayConflict then
      IO.eprintln why; return 2
    let mut source : LLVM2Lean.IR.OsSource := .oracle
    if let some f := cli.stdin then
      try source := .stdin (← IO.FS.readBinFile f).toList
      catch e => IO.eprintln s!"--stdin: {e}"; return 2
    let osStart ← match cli.osConfig with
      | none => pure (Except.ok none)
      | some f => (·.map some) <$> readOsConfig f
    if let .error e := osStart then
      IO.eprintln s!"--os-config: {e}"; return 2
    let mut start := osStart.toOption.join
    if let some f := cli.osReplay then
      match ← readOsReplay f with
      | .error e => IO.eprintln s!"--os-replay: {e}"; return 2
      | .ok (as, calls) => start := some as; source := .replay calls
    let cli := { cli with osStart := start, osSource := source }
    match cli.action with
    | .help => out.putStr usage; return 0
    | .emit dst =>
      let #[file] := cli.files
        | IO.eprintln "--emit-verified takes exactly one input file"; return 2
      let r : Except String String ← try
          let src ← IO.FS.readBinFile file
          match emitVerified file src cli.elabOpts with
          | .ok e => IO.FS.writeFile dst e.text; pure (.ok (e.render file dst))
          | .error r => pure (.error r.render)
        catch e => pure (.error ({ file, verdict := "crash", stage := .parse,
                                    detail := some s!"io: {e}" } : Record).render)
      match r with
      | .ok line => out.putStrLn line; return 0
      | .error line => out.putStrLn line; return 1
    | .assumptions =>
      for file in cli.files do
        let line ← try
            pure (assumptions file (← IO.FS.readBinFile file) cli.elabOpts).render
          catch e => pure (JVal.obj [("file", .str file), ("verdict", .str "crash"),
                                     ("detail", .str s!"io: {e}")]).render
        out.putStrLn line
        out.flush
      return 0
    | .run =>
      for file in cli.files do
        let rec_ ← try
            let src ← IO.FS.readBinFile file
            if cli.exact then pure (cli.runExact file src) else
            if cli.launch then
              pure (match cli.mode with
                | .det =>
                  runLaunchFile cli.fuel file src cli.spec 0 "det" cli.elabOpts cli.fp cli.races
                    cli.maxMem
                | .sched n =>
                  runLaunchFile cli.fuel file src cli.spec n s!"sched:{n}" cli.elabOpts cli.fp
                    cli.races cli.maxMem
                | m => { file, mode := m.name, verdict := "unsupported",
                         detail := some "--launch: only the schedules det and --sched-seed" })
            else pure (runFile cli.fuel file src cli.mode cli.elabOpts cli.fp cli.races
              cli.maxMem cli.ctypeSignedChar cli.osStart cli.osSource)
          catch e => pure { file, mode := cli.mode.name, verdict := "crash", stage := .parse,
                            detail := some s!"io: {e}" }
        out.putStrLn rec_.render
        out.flush
      return 0
