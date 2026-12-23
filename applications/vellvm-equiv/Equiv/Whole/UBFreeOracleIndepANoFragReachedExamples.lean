import Equiv.Whole.UBFreeOracleIndepANoFragAll
import Equiv.Whole.UBFreeOracleIndepAStepMemArgv
import Equiv.Sim.MemIntrCopySiteExamples

/-!
# A reached instance of `NoFragIntrCase`

Here `UBFreeOracleIndepANoFragFn.NoFragIntrCase` (discharged by
`UBFreeOracleIndepANoFragIntr.noFragIntrCase`, and through it consumed by
`UBFreeOracleIndepANoFragAll.noFragReach_of_inv`) is instantiated at a `ReachL`-reached
configuration of a corpus F4 program, where every premise holds.

The program is `data/p3d-programs/F4/memcpy.ll` (`MemIntrCopyExamples.memcpyM`). `@main` is
`i32 ()` (function 0, one block), so the run starts with `startL memcpyM "todo" = some (0, pure [])`.
Its block runs two `alloca`s (pc 0, 1; blocks 3 and 4), a `getelementptr` (pc 2), `store i8 5` into
block 3 (pc 3), and at pc 4 `call @llvm.memcpy(ptr %d, ptr %s, i64 4, i1 false)`
(`MemIntrCopySiteExamples.callL`, an intrinsic callee).

* **Reached configuration.** At the zero oracle, the set-up (`mainSetupG`) followed by five machine
  steps (`machineT`) reaches `@main`'s frame at pc 4 (`reachedB`, kernel evaluation). The
  configuration is `ReachL`-reached (`reachL_stepsL`).
* **The premises of `NoFragIntrCase`** hold there for **every** `A` with
  `ArgvBlocks memcpyM 0 (pure []) A`. Such an `A` exists (`argvBlocks_memcpy`, from
  `UBFreeOracleIndepAStepMem.argvStart`). `ArgvBlocks` bounds `A` below the set-up's block count 3,
  so the frame's registers (pointers into blocks 3 and 4, and `unit`) avoid `A` (`EnvAvoidL`). The
  address table is the set-up's (`AddrsA` from `ArgvBlocks`), and the memory has no fragment byte at
  all (`NoFragAt A`).
* **The call.** At that state, `beginCall` of the `memcpy` returns (`.ok`). Its memory differs from
  the state before at byte 2 of block 4, which receives the copied `5`, so the step writes bytes.
  `noFragIntrCase` gives `NoFragAt A` afterwards (`noFragIntr_reached`). The same is decided
  directly on the returned memory (`noFragAt_after_decided`), which agrees.

Everything is reached: the set-up, the five steps and the `beginCall` run are the semantics'
own functions evaluated by the kernel. Nothing is constructed by hand.
-/

namespace Equiv.Whole.UBFreeOracleIndepANoFragReachedExamples

open LLVM2Lean FVM LLVM2Lean.IR Equiv.Whole
open Equiv.Whole.UBFreeOracleIndepAReach Equiv.Whole.UBFreeOracleIndepANoFrag
open Equiv.Whole.UBFreeOracleIndepANoFragFn
open Equiv.Whole.UBFreeOracleIndepB (NotFrag EnvAvoidL PAvoid VAvoid AddrsA)
open Equiv.Whole.UBFreeOracleIndepAStepMem (ArgvBlocks)
open Equiv.Ops.MemIntrCopyExamples (memcpyP memcpyM inF4_memcpy corrP_memcpy)
open Equiv.Sim.MemIntrCopySiteExamples (callL)

set_option autoImplicit false

/-! ## The setting -/

/-- `memcpy.ll`'s `@main`, `i32 ()`. -/
def fn0 : Func := memcpyM.funcs[0]'(by decide +kernel)

theorem fn0_get : memcpyM.funcs[0]? = some fn0 := Array.getElem?_eq_getElem _

theorem start_memcpy : startL memcpyM "todo" = some (0, pure []) :=
  Equiv.Whole.Glue.startL_main0 (fn := fn0) (by decide +kernel) fn0_get (by decide +kernel)

theorem setting_memcpy : UBFreeF4.Setting memcpyP memcpyM "todo" :=
  ⟨inF4_memcpy, by decide +kernel, corrP_memcpy, by unfold FileOk; decide +kernel,
    GlueF3.argcFileOk_todo memcpyM⟩

theorem inSetting_memcpy : InSetting memcpyM 0 (pure []) Orc.zero :=
  ⟨memcpyP, "todo", setting_memcpy, start_memcpy, libOk_zero memcpyM "todo"⟩

/-- The run has argv blocks (so the `∀ A` of `noFragIntr_reached` is not vacuous). -/
theorem argvBlocks_memcpy : ∃ A, ArgvBlocks memcpyM 0 (pure []) A :=
  UBFreeOracleIndepAStepMem.argvStart memcpyP memcpyM "todo" setting_memcpy 0 (pure []) start_memcpy

/-! ## The call instruction -/

/-- `@main`'s block 0. -/
def b0 : Block := fn0.blocks[0]'(by decide +kernel)

theorem b0_mem : b0 ∈ fn0.blocks.toList := Array.mem_toList_iff.mpr (Array.getElem_mem _)

/-- `@main`'s block 0 holds the `memcpy` call at index 4. -/
theorem inst4 : b0.insts[4]? = some (.call callL) := by rfl

theorem callL_callee : callL.callee = .intrinsic .memcpy := by rfl

theorem call_mem : ∃ b ∈ fn0.blocks.toList, Inst.call callL ∈ b.insts :=
  ⟨b0, b0_mem, List.mem_of_getElem? inst4⟩

theorem callL4_memcpy : Equiv.Corr.callL4 (Equiv.Corr.hasAllocaL fn0) callL = true := by
  decide +kernel

/-! ## Bool checks and their soundness -/

/-- `n` machine steps from `x`, while they continue. -/
def stepsL (m : Module) (o : Orc) : Nat → MCfg → Option MCfg
  | 0, x => some x
  | n + 1, x => match machineT {} m o x with
    | .ret _ (.inl x') => stepsL m o n x'
    | _ => none

theorem reachL_stepsL {m : Module} {f : FnId} {args : M (List Val)} {o : Orc} :
    ∀ (n : Nat) {x y : MCfg}, ReachL m f args o x → stepsL m o n x = some y → ReachL m f args o y
  | 0, _, _, hx, h => by cases h; exact hx
  | n + 1, x, _, hx, h => by
    unfold stepsL at h
    split at h
    · rename_i l x' hs
      exact reachL_stepsL n (ReachL.step hx hs) h
    · cases h

/-- No byte of `mm` is a pointer fragment. -/
def noFragsB (mm : Mem) : Bool :=
  mm.contents.toList.all fun (e : (BlockId × Nat) × Byte) =>
    match e.2 with
    | .frag .. => false
    | _ => true

theorem noFragAt_of_noFragsB {mm : Mem} (h : noFragsB mm = true) (A : List BlockId) :
    NoFragAt A mm := by
  intro b _ k
  cases e : mm.byteAt b k with
  | frag q j as =>
    exfalso
    unfold Mem.byteAt at e
    rw [Std.ExtTreeMap.getD_eq_getD_getElem?] at e
    cases hv : mm.contents[(b, k)]? with
    | none => rw [hv] at e; cases e
    | some v =>
      rw [hv] at e
      simp only [Option.getD_some] at e
      subst e
      have hm := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.mpr hv
      have := List.all_eq_true.mp h _ hm
      simp at this
  | _ => trivial

/-- A register value that names no block below `n`: an integer, `unit`, or a pointer into a block
`≥ n`. -/
def vHighB (n : Nat) : Val → Bool
  | .int .. => true
  | .unit => true
  | .ptr (.val q) => decide (n ≤ q.blk)
  | _ => false

theorem vAvoid_of_vHighB {n : Nat} {A : List BlockId} (hA : ∀ b ∈ A, b < n) {v : Val}
    (h : vHighB n v = true) : VAvoid A v := by
  cases v with
  | int w v => exact .int w v
  | unit => exact .unit
  | ptr p =>
    cases p with
    | val q =>
      have hq : n ≤ q.blk := of_decide_eq_true h
      exact .ptr _ (PAvoid.val fun hm => absurd (hA _ hm) (Nat.not_lt.mpr hq))
    | _ => cases h
  | _ => cases h

/-- The `beginCall` of the `memcpy` at `@main`'s registers `ρ`, as the main thread. -/
def bcRun (ρ : Env) (s : St) : T Event (Except Outcome (CallTarget ⊕ Val) × St) :=
  (haveI : Who := Who.main; (beginCall {} memcpyM fn0 ρ callL : M (CallTarget ⊕ Val))).run Orc.zero s

/-- The table fields `AddrsA` reads are the same. -/
def addrsSameB (a a' : Addrs) : Bool :=
  decide (a.globals = a'.globals) && decide (a.funcs = a'.funcs) && decide (a.decls = a'.decls) &&
    decide (a.blocks = a'.blocks)

theorem addrsA_of_same {A : List BlockId} {a a' : Addrs} (h : addrsSameB a' a = true)
    (hA : AddrsA A a) : AddrsA A a' := by
  simp only [addrsSameB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hg, hf⟩, hd⟩, hb⟩ := h
  exact ⟨hA.null, hg ▸ hA.globals, hf ▸ hA.funcs, hd ▸ hA.decls, hb ▸ hA.blocks⟩

/-- The decidable form of `reached`: the set-up returns at the zero oracle with 3 blocks; five
machine steps reach `@main`'s frame at pc 4 with the set-up's table, registers above block 2 and no
fragment byte; and `beginCall` of the `memcpy` there returns with no fragment byte and a changed
byte 2 of block 4. Evaluated by the kernel. -/
def reachedB : Bool :=
  match (mainSetupG memcpyM 0 (pure [])).run Orc.zero St.init with
  | .ret _ (.ok c, s0) =>
    match stepsL memcpyM Orc.zero 5 (.call c rootStack, s0) with
    | some (.exec (.fn fr) _, s) =>
      fr.fn == 0 && fr.blk == 0 && fr.pc == 4 && s0.mem.blocks.size == 3 &&
        addrsSameB s.addrs s0.addrs && fr.env.toList.all (vHighB 3) && noFragsB s.mem &&
        match bcRun fr.env s with
        | .ret _ (.ok _, s') =>
          noFragsB s'.mem && decide (s'.mem.byteAt 4 2 ≠ s.mem.byteAt 4 2)
        | _ => false
    | _ => false
  | _ => false

set_option maxRecDepth 100000 in
/-- **The reached configuration** and its `beginCall` run (kernel evaluation of `reachedB`). -/
theorem reached : ∃ (l0 : List Event) (c : CallTarget) (s0 : St) (fr : FnFrame) (st : List CallFrame)
    (s : St) (l : List Event) (r : CallTarget ⊕ Val) (s' : St),
    (mainSetupG memcpyM 0 (pure [])).run Orc.zero St.init = .ret l0 (.ok c, s0) ∧
    stepsL memcpyM Orc.zero 5 (.call c rootStack, s0) = some (.exec (.fn fr) st, s) ∧
    fr.fn = 0 ∧ fr.blk = 0 ∧ fr.pc = 4 ∧ s0.mem.blocks.size = 3 ∧ addrsSameB s.addrs s0.addrs = true ∧
    fr.env.toList.all (vHighB 3) = true ∧ noFragsB s.mem = true ∧
    bcRun fr.env s = .ret l (.ok r, s') ∧ noFragsB s'.mem = true ∧
    s'.mem.byteAt 4 2 ≠ s.mem.byteAt 4 2 := by
  have h : reachedB = true := by decide +kernel
  unfold reachedB at h
  split at h
  · rename_i l0 c s0 hs
    split at h
    · rename_i fr st s h5
      split at h
      · rename_i l r s' hb
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
        obtain ⟨⟨⟨⟨⟨⟨⟨hfn, hblk⟩, hpc⟩, hsz⟩, had⟩, henv⟩, hnf⟩, hnf', hne⟩ := h
        exact ⟨l0, c, s0, fr, st, s, l, r, s', hs, h5, hfn, hblk, hpc, hsz, had, henv, hnf, hb,
          hnf', hne⟩
      · simp at h
    · simp at h
  · cases h

/-! ## The instance -/

/-- **A reached instance of `NoFragIntrCase`'s setting.** On `memcpy.ll` at the zero oracle,
`@main`'s frame `fr` at pc 4 (the `call @llvm.memcpy`) is `ReachL`-reached in state `s`, and its
`beginCall` returns in `s'`, which differs from `s` at byte 2 of block 4 (the copy writes). For
every `A` with `ArgvBlocks memcpyM 0 (pure []) A` (one exists: `argvBlocks_memcpy`), the premises of
`NoFragIntrCase` hold: `InSetting`, `NoFragAt A s.mem`, `AddrsA A s.addrs`, the call in `@main`'s
body, `EnvAvoidL A fn0 fr.env`, `callL4` and an intrinsic callee. `noFragIntrCase` then gives
`NoFragAt A s'.mem`. -/
theorem noFragIntr_reached : ∃ (fr : FnFrame) (st : List CallFrame) (s : St) (l : List Event)
    (r : CallTarget ⊕ Val) (s' : St),
    ReachL memcpyM 0 (pure []) Orc.zero (.exec (.fn fr) st, s) ∧
    memcpyM.funcs[fr.fn]? = some fn0 ∧ fr.blk = 0 ∧ fr.pc = 4 ∧
    b0.insts[fr.pc]? = some (.call callL) ∧ callL.callee = .intrinsic .memcpy ∧
    (haveI : Who := Who.main;
      (beginCall {} memcpyM fn0 fr.env callL : M (CallTarget ⊕ Val))).run Orc.zero s =
        .ret l (.ok r, s') ∧
    s'.mem.byteAt 4 2 ≠ s.mem.byteAt 4 2 ∧
    ∀ A, ArgvBlocks memcpyM 0 (pure []) A →
      NoFragAt A s.mem ∧ AddrsA A s.addrs ∧ EnvAvoidL A fn0 fr.env ∧ NoFragAt A s'.mem := by
  obtain ⟨l0, c, s0, fr, st, s, l, r, s', hs, h5, hfn, hblk, hpc, hsz, had, henv, hnf, hb, -, hne⟩ :=
    reached
  have hR : ReachL memcpyM 0 (pure []) Orc.zero (.exec (.fn fr) st, s) :=
    reachL_stepsL 5 (ReachL.start hs) h5
  have hfe : memcpyM.funcs[fr.fn]? = some fn0 := by rw [hfn]; exact fn0_get
  refine ⟨fr, st, s, l, r, s', hR, hfe, hblk, hpc, hpc ▸ inst4, callL_callee, hb, hne,
    fun A hB => ?_⟩
  obtain ⟨-, hAA0, -, hlt⟩ := hB Orc.zero l0 c s0 hs
  have hlt3 : ∀ b ∈ A, b < 3 := fun b hb => hsz ▸ hlt b hb
  have hN := noFragAt_of_noFragsB hnf A
  have hAA := addrsA_of_same had hAA0
  have hEA : EnvAvoidL A fn0 fr.env := EnvAvoidL.of_all fun v hv =>
    vAvoid_of_vHighB hlt3 (List.all_eq_true.mp henv v hv)
  exact ⟨hN, hAA, hEA,
    UBFreeOracleIndepANoFragIntr.noFragIntrCase memcpyM 0 (pure []) Orc.zero A inSetting_memcpy hB
      fr st s hR hN hAA fn0 callL hfe call_mem hEA callL4_memcpy ⟨_, callL_callee⟩ l r s' hb⟩

/-- **Cross-check**: `NoFragAt A` after the call, decided directly on the returned memory (for every
`A`: it has no fragment byte at all). It agrees with `noFragIntrCase`'s conclusion. -/
theorem noFragAt_after_decided : ∃ (fr : FnFrame) (st : List CallFrame) (s : St) (l : List Event)
    (r : CallTarget ⊕ Val) (s' : St),
    ReachL memcpyM 0 (pure []) Orc.zero (.exec (.fn fr) st, s) ∧ fr.pc = 4 ∧
    (haveI : Who := Who.main;
      (beginCall {} memcpyM fn0 fr.env callL : M (CallTarget ⊕ Val))).run Orc.zero s =
        .ret l (.ok r, s') ∧
    ∀ A, NoFragAt A s'.mem := by
  obtain ⟨_, _, _, fr, st, s, l, r, s', hs, h5, -, -, hpc, -, -, -, -, hb, hnf', -⟩ := reached
  exact ⟨fr, st, s, l, r, s', reachL_stepsL 5 (ReachL.start hs) h5, hpc, hb,
    noFragAt_of_noFragsB hnf'⟩

end Equiv.Whole.UBFreeOracleIndepANoFragReachedExamples
