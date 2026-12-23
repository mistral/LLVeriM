# Cross-thread activation limits (T1–T5)

Programs where another thread acts during, or after, a call whose parameters restrict it: the
cases the registry of live rooted activations (`LLVM2Lean/IR/Concurrency/Registry.lean`, docs:
threads and GPU launches, "Activations across threads") decides. Each `.ll` file names in its header
the configuration it runs under, the verdict without the registry and the target, LangRef's.
`Pinned.lean` runs them in the pool over the registry (`runThreadsR`, the program the interpreter
runs a module that spawns with) over 72 sampled schedules and pins the targets (`#guard`), then
without the registry (`runThreads`, each thread judging by its own activations) to show what the
registry changed, then the same accesses made by the calling thread (controls), which the sequential
semantics judges as the targets say.

| program | what | config | without the registry | over the registry (target) |
|---|---|---|---|---|
| `t1_noalias_during.ll` | worker stores to `@g` through `@g` while `f(ptr noalias %p)`, which stored through `%p`, runs | `noaliasExact` | `exit 2` | `ub in 1` |
| `t2_noalias_after.ll` | the same store after `f` returned | `noaliasExact` | `exit 2` | `exit 2` |
| `t3_captures_during.ll` | worker stores through `f`'s `captures(none)` argument, captured to `@slot`, while `f` runs | default | `ub in 1` (false UB) | `exit 3` |
| `t3b_captures_after.ll` | the same store after `f` returned | default | `ub in 1` | `ub in 1` |
| `t4_nofreeobj_during.ll` | worker frees the object of `f(ptr nofreeobj %p)` while `f` runs | default | `exit 0` | `ub in 1` |
| `t4b_nofreeobj_after.ll` | the same free after `f` returned | default | `exit 0` | `exit 0` |
| `t5_envheld_shared.ll` | worker, spawned first, calls an external that may write after `f(ptr captures(none) %p)` handed `%p` to an external that may keep it and returned | default | `exit 0` | `unsupported in 1` (the kept pointer: the environment may or may not hold it) |

Every target holds on every schedule: each program orders the other thread's action after the
call's entry and before its exit (or after its exit) with `release`/`acquire` handshakes, so the
interval the registry uses and LangRef's happens-before agree on these programs. T1 and T2 need
`SemCfg.noaliasExact`, on by default; `SemCfg.relaxed`, the interpreter's `--relaxed`, does not
check `noalias` (docs: attributes and operand bundles, "noalias as a caller assumption"). The other
five give their targets in the interpreter (`llvm2lean-run`) too under `--sched-seed N` (under
`det`, which always picks the lowest ready thread, `main` spins in T3 and T4 until the fuel runs
out).

What the registry loses (docs: threads and GPU launches, "What cross-thread checks miss"): its
vector clocks (`Reg.hb`) do not see an environment step's synchronisation (`Reg.envSyncs`); a
verdict such a step could change is `unsupported` (`LLVM2Lean/IR/Concurrency/Registry.lean`, module
doc).

Lake does not track the `.ll` files (`include_str`): touch `Pinned.lean` after editing one.
