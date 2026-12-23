import Equiv.Whole.RelF4

/-!
# argv's block at F4's entry (citation and mutations)

The lemma states that after `argvSetupL` (module
globals allowed), argv's block has kind `global`, is alive, is not hidden, and `μ0.pad` is false on
it. That discharges `hkind`/`hlive`/`hpad` of `GlueF4.e1ok_main_argc_F4`'s `hlock`
(= `RelF4.lock_main_argc_F4`'s premises).

**The lemma holds**, for every `ModF4` module (globals allowed; no `m.globals = #[]`):
* `Ops.MemF3InitF4Live.memF3_init_F4_argc_live` and its extension
  `Whole.EntryLogF4.memF3_init_F4_argc_log4` conclude, at `mainSetupL`'s end state `sL` and the
  entry map `μ0`: `(sL.mem.meta? pl.blk).isSome`, `∀ k, … → k.kind = .global`,
  `∀ k, … → k.live = .alive ∧ k.hidden = false`, `pl.tags = []` and `∀ o, μ0.pad pl.blk o = false`.
* `GlueF4.entry_main_argc_F4` exports them, and `GlueF4.e1ok_main_argc_F4_key` passes them to
  `hlock` as `hkind hlive … hpad`; `F4.equiv_F4` closes `hlock` with `RelF4.lock_main_argc_F4`.
  So `hkind`/`hlive`/`hpad` are not premises of `equiv_F4`.
* Positive instance with a module global: `Ops.MemF3InitF4LiveExamples.memF3_A_live`
  (`argc_f4.ll`, `@g = global i32 7`, `i32 @main(i32, ptr)`,
  zero-oracle `mainSetupL` run); with a `constant` global: `MemF3InitF4ConstExamples.memF3_A_const`
  on `argc_const_f4.ll` uses the same lemma. Through a lock:
  `PrefixLockLkArgcExamples.lockAt_main_argc_real` consumes `memF3_init_F4_argc_log4` for every F4
  program.

**Rule 6, the mutations this file adds.** `lock_main_argc_F4` uses `hlive`/`hpad` only for
`ArgsLiveF4`'s `GlobalConstAid` clause (a global/const argument is alive, visible and unpadded).
These show that clause is not vacuous at `@main`'s arguments `mainArgs (a, some [aid])`: whatever the
position, memory and LLVM2Lean values, `ArgsLiveF4` fails when argv's block is global but
* hidden (`hidden_argv_not_argsLiveF4`),
* padded at some offset (`padded_argv_not_argsLiveF4`), or
* not alive (`dead_argv_not_argsLiveF4`).
`RelF3Examples.stack_argv_not_argsLive` is the F3 mutation of `hkind`.

Standard axioms only; no `sorry`, no `native_decide`.
-/

namespace Equiv.Whole.ArgvLiveF4Examples

open LLVM2Lean.IR Equiv.Whole.RunHypF3
open Equiv.Bridge (MemMap)
open Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- `argv` is an argument of `@main` whose only allocation id is `aid`. -/
theorem argv_mem (a : Z) (aid : N) :
    ∃ x ∈ Equiv.Sim.VInstr.mainArgs (a, some [aid]), aid ∈ RelF3.dvAids x.2 :=
  ⟨(DTYPE_Base DTYPE_Pointer, DVALUE_Base (DVALUE_Pointer (a, some [aid]))),
    by simp [Equiv.Sim.VInstr.mainArgs], by simp [RelF3.dvAids, Equiv.Bridge.VPtr.aid?]⟩

/-- `ArgsLiveF4` at `@main`'s arguments with argv on a global block gives that block alive, visible
and unpadded (the `GlobalConstAid` clause). -/
theorem argv_block_of_argsLiveF4 {μ : MemMap} {x : VPos} {mem : Mem} {a : Z} {aid : N}
    {vs : List Val} {b : BlockId} {r : Z} {k : BlockMeta}
    (hb : μ.ι.blockOf aid = some (b, r)) (hk : mem.meta? b = some k) (hg : k.kind = .global)
    (h : RelF4.ArgsLiveF4 μ x mem (Equiv.Sim.VInstr.mainArgs (a, some [aid])) vs) :
    k.live = .alive ∧ k.hidden = false ∧ ∀ o, μ.pad b o = false := by
  obtain ⟨y, hy, ha⟩ := argv_mem a aid
  obtain ⟨b', r', k', hb', hk', hl, hh, hp⟩ := (h.2.2 y hy aid ha).1 ⟨b, r, k, hb, hk, .inl hg⟩
  rw [hb] at hb'; cases hb'; rw [hk] at hk'; cases hk'
  exact ⟨hl, hh, hp⟩

/-- **Mutation (`hlive`'s visibility half)**: a hidden global argv block breaks `ArgsLiveF4`. -/
theorem hidden_argv_not_argsLiveF4 (μ : MemMap) (x : VPos) (mem : Mem) (a : Z) (aid : N)
    (b : BlockId) (r : Z) (k : BlockMeta) (vs : List Val)
    (hb : μ.ι.blockOf aid = some (b, r)) (hk : mem.meta? b = some k) (hg : k.kind = .global)
    (hh : k.hidden = true) :
    ¬ RelF4.ArgsLiveF4 μ x mem (Equiv.Sim.VInstr.mainArgs (a, some [aid])) vs := by
  intro h
  have := (argv_block_of_argsLiveF4 hb hk hg h).2.1
  rw [hh] at this; cases this

/-- **Mutation (`hpad`)**: a global argv block with padding at some offset breaks `ArgsLiveF4`. -/
theorem padded_argv_not_argsLiveF4 (μ : MemMap) (x : VPos) (mem : Mem) (a : Z) (aid : N)
    (b : BlockId) (r : Z) (k : BlockMeta) (vs : List Val) (o : Nat)
    (hb : μ.ι.blockOf aid = some (b, r)) (hk : mem.meta? b = some k) (hg : k.kind = .global)
    (hp : μ.pad b o = true) :
    ¬ RelF4.ArgsLiveF4 μ x mem (Equiv.Sim.VInstr.mainArgs (a, some [aid])) vs := by
  intro h
  have := (argv_block_of_argsLiveF4 hb hk hg h).2.2 o
  rw [hp] at this; cases this

/-- **Mutation (`hlive`'s liveness half)**: a global argv block that is not alive breaks
`ArgsLiveF4`. -/
theorem dead_argv_not_argsLiveF4 (μ : MemMap) (x : VPos) (mem : Mem) (a : Z) (aid : N)
    (b : BlockId) (r : Z) (k : BlockMeta) (vs : List Val)
    (hb : μ.ι.blockOf aid = some (b, r)) (hk : mem.meta? b = some k) (hg : k.kind = .global)
    (hd : k.live ≠ .alive) :
    ¬ RelF4.ArgsLiveF4 μ x mem (Equiv.Sim.VInstr.mainArgs (a, some [aid])) vs :=
  fun h => hd (argv_block_of_argsLiveF4 hb hk hg h).1

end Equiv.Whole.ArgvLiveF4Examples
