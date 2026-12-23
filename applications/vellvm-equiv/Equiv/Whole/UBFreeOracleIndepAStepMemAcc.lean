import Equiv.Whole.UBFreeOracleIndepAStepMem
import Equiv.Whole.UBFreeOracleIndepAMemJ
import Equiv.Whole.UBFreeOracleIndepAFrame
import Equiv.Whole.UBFreeOracleIndepAAux

/-!
# Oracle independence (A): the memory-access hypotheses, bundled

One named hypothesis per reached state, `MemJ4` not restated. The three cases of
`UBFreeOracleIndepAStepMem` (`MemCase P` for `IsLoad`, `IsStore`, `IsMemIntr`) need, at both
configurations, facts that no route branch proves at reached states yet. This file names them once:

* `MemAccHyp A fn fr s`: the memory satisfies `MemJ4 A` (`.c2`: placed, and no pointer fragment
  outside the argv blocks `A`); the address table avoids `A` (`AddrsA`, (B)); the null block and the
  globals' blocks are live (`BlkLive`); and the frame's registers avoid `A` except argv registers
  (`EnvAvoidL`, (B)).
* `MemCaseH P`: `MemCase P` with `MemAccHyp A` of both configurations as extra premises, for one
  `A`. The cases are proved in this form.
* `MemAccReach`: the bundle at reached `.mem` frames, the one open premise these cases leave.
* `memCase_of_H : MemAccReach → MemCaseH P → MemCase P`.

`MemAccReach`'s parts come from: `Placed` (`UBFreeOracleIndepAAux`, `wf_of_reach_F4`), `noFrag` (the reach
invariant), `AddrsA`/`BlkLive` of the globals (the start state, kept by every step), and
`EnvAvoidL` (the walk's register invariant).

`memAccReach_of` splits `MemAccReach` into the argv blocks of a run (`ArgvStartStmt`, one `A` per
run, for all oracles) and four invariants of reached configurations: `WfReach`, `NoFragReach`,
`AddrsReach` and `EnvAvoidReach`.

**Status: statements and proofs** of `memCase_of_H`, `memCaseH_of_case`,
`memAccHyp_of_reach` and `memAccReach_of`, with no `sorry`. `ArgvStartStmt`, the four reach
invariants and the three `MemCaseH` cases are open.
-/

namespace Equiv.Whole.UBFreeOracleIndepAStepMem
open LLVM2Lean FVM LLVM2Lean.IR
open Equiv.Whole Equiv.Whole.UBFreeOracleIndepB Equiv.Whole.UBFreeOracleIndepARoute
open Equiv.Whole.UBFreeOracleIndepAAssemble Equiv.Whole.UBFreeOracleIndepACompose
open Equiv.Whole.UBFreeOracleIndepAStepKind Equiv.Whole.UBFreeOracleIndepAMemJ
open Equiv.Whole.UBFreeOracleIndepAFrame
set_option autoImplicit false

/-- **The memory-access hypotheses at one configuration** `(.exec (.fn fr) st, s)` of function
`fn`, for the argv blocks `A`. -/
structure MemAccHyp (A : List BlockId) (fn : Func) (fr : FnFrame) (s : St) : Prop where
  /-- `.c2`'s memory invariant: placed, no pointer fragment outside `A`. -/
  memJ : MemJ4 A s.mem
  /-- The address table avoids `A`. -/
  addrs : AddrsA A s.addrs
  /-- The null block is live. -/
  nullLive : BlkLive s.mem 0
  /-- The globals' blocks are live. -/
  globLive : ∀ (g : Nat) (q : Ptr), s.addrs.globals[g]? = some q → BlkLive s.mem q.blk
  /-- The frame's registers avoid `A`, except argv registers. -/
  env : EnvAvoidL A fn fr.env

/-- **`MemCase P` under the memory-access hypotheses** of both configurations, for one `A`. -/
def MemCaseH (P : Inst → Prop) : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m : Module) (file : String), UBFreeF4.Setting p m file →
    UBFreeOracleIndep.NoWrapGep p →
    ∀ (f : FnId) (args : M (List Val)), startL m file = some (f, args) →
    ∀ (o : Orc), LibOk m file o →
    ∀ (fr : FnFrame) (st : List CallFrame) (s s' : St),
      ReachL m f args o (.exec (.fn fr) st, s) → ReachL m f args Orc.zero (.exec (.fn fr) st, s') →
      StRen s s' → InvOwn4 (.exec (.fn fr) st, s) → InvOwn4 (.exec (.fn fr) st, s') →
      ∀ (fn : Func) (b : Block) (i : Inst), m.funcs[fr.fn]? = some fn →
        fn.blocks[fr.blk]? = some b → b.insts[fr.pc]? = some i → P i →
      ∀ (A : List BlockId), MemAccHyp A fn fr s → MemAccHyp A fn fr s' →
        FnSim m fr o s s'

/-- The `load` case under the hypotheses. -/
abbrev LoadCaseH : Prop := MemCaseH IsLoad
/-- The `store` case under the hypotheses. -/
abbrev StoreCaseH : Prop := MemCaseH IsStore
/-- The memory-intrinsic case under the hypotheses. -/
abbrev IntrCaseH : Prop := MemCaseH IsMemIntr

/-- **The bundle at reached `.mem` frames**: both reached configurations of a frame whose
instruction is a memory instruction satisfy `MemAccHyp A` for one `A`. -/
def MemAccReach : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m : Module) (file : String), UBFreeF4.Setting p m file →
    ∀ (f : FnId) (args : M (List Val)), startL m file = some (f, args) →
    ∀ (o : Orc), LibOk m file o →
    ∀ (fr : FnFrame) (st : List CallFrame) (s s' : St),
      ReachL m f args o (.exec (.fn fr) st, s) → ReachL m f args Orc.zero (.exec (.fn fr) st, s') →
      StRen s s' → InvOwn4 (.exec (.fn fr) st, s) → InvOwn4 (.exec (.fn fr) st, s') →
      ∀ (fn : Func) (b : Block) (i : Inst), m.funcs[fr.fn]? = some fn →
        fn.blocks[fr.blk]? = some b → b.insts[fr.pc]? = some i → instKind i = .mem →
      ∃ A, MemAccHyp A fn fr s ∧ MemAccHyp A fn fr s'

/-- **A case from its hypothesis form and the bundle.** -/
theorem memCase_of_H {P : Inst → Prop} (hP : ∀ i, P i → instKind i = .mem) (hR : MemAccReach)
    (h : MemCaseH P) : MemCase P := by
  intro p m file hs hg f args hst o hl fr st s s' hx hx' hr hi hi' fn b i hfn hb hin hPi
  obtain ⟨A, hA, hA'⟩ := hR p m file hs f args hst o hl fr st s s' hx hx' hr hi hi' fn b i hfn hb hin
    (hP i hPi)
  exact h p m file hs hg f args hst o hl fr st s s' hx hx' hr hi hi' fn b i hfn hb hin hPi A hA hA'

/-- **The hypothesis form loses nothing**: a case gives its hypothesis form. -/
theorem memCaseH_of_case {P : Inst → Prop} (h : MemCase P) : MemCaseH P := by
  intro p m file hs hg f args hst o hl fr st s s' hx hx' hr hi hi' fn b i hfn hb hin hPi _ _ _
  exact h p m file hs hg f args hst o hl fr st s s' hx hx' hr hi hi' fn b i hfn hb hin hPi

/-- **`StepSimAOn .mem` from the bundle and the three cases in hypothesis form.** -/
theorem stepSimA_mem_of_casesH (hR : MemAccReach) (hL : LoadCaseH) (hS : StoreCaseH)
    (hI : IntrCaseH) : StepSimAOn .mem :=
  stepSimA_mem_of_cases (memCase_of_H (fun _ => instKind_of_load) hR hL)
    (memCase_of_H (fun _ => instKind_of_store) hR hS) (memCase_of_H (fun _ => instKind_of_intr) hR hI)

/-! ## The bundle from reach invariants

`MemAccReach` splits into one invariant of reached configurations per field of `MemAccHyp`, each
for a run's argv blocks `A`. `A` is fixed per run by `ArgvBlocks`: it holds of the state the
set-up returns at every oracle, so the configurations at `o` and at `Orc.zero` share it (the
set-up's block ids do not depend on the oracle; `argvSetupL` allocates the string and the `argv`
array after `initModule`, and (B)'s `setup_memJ` gives `MemJ A` and `AddrsA A` at each oracle).
The owners prove these by induction on `ReachL` from `ArgvBlocks`. -/

/-- **The argv blocks of a run**: every returning set-up of `main` (at any oracle) leaves a memory
with `MemJ4 A`, an address table avoiding `A`, a call target whose arguments avoid `A` except
`@main`'s `argv` (`ArgvC`), and every block of `A` allocated (below the memory's block count).

The last conjunct excludes ids the set-up has not allocated yet: without
it `A ++ [N]` with `N` the next block id satisfies the other three, and the block a later `alloca` or
`malloc` returns would be in `A`, so no reached register could be shown to avoid `A`. -/
def ArgvBlocks (m : Module) (f : FnId) (args : M (List Val)) (A : List BlockId) : Prop :=
  ∀ (o : Orc) (l : List Event) (c : CallTarget) (s : St),
    (mainSetupG m f args).run o St.init = .ret l (.ok c, s) →
      MemJ4 A s.mem ∧ AddrsA A s.addrs ∧ (∀ i v, c.args[i]? = some v → VAvoid A v ∨ ArgvC m c i) ∧
        ∀ b ∈ A, b < s.mem.blocks.size

/-- **Every run in the setting has argv blocks** (one `A` for all oracles). -/
def ArgvStartStmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m : Module) (file : String), UBFreeF4.Setting p m file →
    ∀ (f : FnId) (args : M (List Val)), startL m file = some (f, args) →
      ∃ A, ArgvBlocks m f args A

/-- **Reached memories are well formed, and the null block and the globals' blocks live**: the
`Wf` and `BlkLive` halves of `UBFreeOracleIndepAAux` (`auxReach_stmt`: `Wf ∧ GlobOk`). -/
def WfReach : Prop :=
  ∀ m f args o, UBFreeOracleIndepAReach.InSetting m f args o → ∀ x, ReachL m f args o x →
    x.2.mem.Wf ∧ BlkLive x.2.mem 0 ∧
      ∀ (g : Nat) (q : Ptr), x.2.addrs.globals[g]? = some q → BlkLive x.2.mem q.blk

/-- **No pointer fragment outside the argv blocks, at reached memories** (F4 stores no pointer:
`memTyL`). -/
def NoFragReach : Prop :=
  ∀ m f args o (A : List BlockId), UBFreeOracleIndepAReach.InSetting m f args o →
    ArgvBlocks m f args A → ∀ x, ReachL m f args o x →
      ∀ b, b ∉ A → ∀ k, NotFrag (x.2.mem.byteAt b k)

/-- **Reached address tables avoid the argv blocks.** -/
def AddrsReach : Prop :=
  ∀ m f args o (A : List BlockId), UBFreeOracleIndepAReach.InSetting m f args o →
    ArgvBlocks m f args A → ∀ x, ReachL m f args o x → AddrsA A x.2.addrs

/-- **Reached function frames' registers avoid the argv blocks**, except `@main`'s `argv`. -/
def EnvAvoidReach : Prop :=
  ∀ m f args o (A : List BlockId), UBFreeOracleIndepAReach.InSetting m f args o →
    ArgvBlocks m f args A → ∀ (fr : FnFrame) (st : List CallFrame) (s : St),
      ReachL m f args o (.exec (.fn fr) st, s) →
      ∀ fn, m.funcs[fr.fn]? = some fn → EnvAvoidL A fn fr.env

/-- `MemAccHyp` of a reached function frame, from the reach invariants. -/
theorem memAccHyp_of_reach (hW : WfReach) (hN : NoFragReach) (hA : AddrsReach)
    (hE : EnvAvoidReach) {m : Module} {f : FnId} {args : M (List Val)} {o : Orc}
    {A : List BlockId} (hC : UBFreeOracleIndepAReach.InSetting m f args o)
    (hB : ArgvBlocks m f args A) {fr : FnFrame} {st : List CallFrame} {s : St}
    (hx : ReachL m f args o (.exec (.fn fr) st, s)) {fn : Func} (hfn : m.funcs[fr.fn]? = some fn) :
    MemAccHyp A fn fr s := by
  obtain ⟨hw, h0, hg⟩ := hW m f args o hC _ hx
  exact ⟨⟨hw.placed, hN m f args o A hC hB _ hx⟩, hA m f args o A hC hB _ hx, h0, hg,
    hE m f args o A hC hB fr st s hx fn hfn⟩

/-- **The bundle from the reach invariants**: `MemAccReach` from the argv blocks at the start and
the four invariants of reached configurations. -/
theorem memAccReach_of (hS : ArgvStartStmt) (hW : WfReach) (hN : NoFragReach) (hA : AddrsReach)
    (hE : EnvAvoidReach) : MemAccReach := by
  intro p m file hs f args hst o hl fr st s s' hx hx' _ _ _ fn _ _ hfn _ _ _
  obtain ⟨A, hB⟩ := hS p m file hs f args hst
  exact ⟨A, memAccHyp_of_reach hW hN hA hE ⟨p, file, hs, hst, hl⟩ hB hx hfn,
    memAccHyp_of_reach hW hN hA hE ⟨p, file, hs, hst, libOk_zero m file⟩ hB hx' hfn⟩

/-- **`WfReach` from `UBFreeOracleIndepAAux`**: `auxReach_stmt`'s `Mem.Wf ∧ GlobOk` gives `Wf` and the liveness of
block 0 and of the globals' blocks. -/
theorem wfReach_of_aux (h : UBFreeOracleIndepAAux.auxReach_stmt) : WfReach := by
  intro m f args o hC x hx
  obtain ⟨hw, hg⟩ := h m f args o hC x hx
  exact ⟨hw, (hg 0 (.inl rfl)).1, fun g q hq => (hg q.blk (.inr ⟨g, q, hq, rfl⟩)).1⟩

end Equiv.Whole.UBFreeOracleIndepAStepMem
