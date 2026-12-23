import Equiv.Whole.RelF4Walk
import Equiv.Ops.MemF3InitF4ConstExamples

/-!
# `ConstBlocksGlobal.mono` across real steps of `argc_const_f4.ll`

Rule 6 for `RelF4.ConstBlocksGlobal.mono` on a real run. The run is
`argc_const_f4.ll` (`@c = constant i32 7`; `@main` loads `@c`, adds `%argc`, returns) under
`Exec.run` at the zero oracle `o0`, after `mainSetupL` (`MemF3InitF4ConstExamples.mC`).

* `c1` is the machine configuration after one machine step: `@main`'s frame, entered at block 0,
  `pc = 0`. The instruction at that position is `%v = load i32, ptr @c, align 4`.
* `c2` is the configuration after the next step, which is that load. The frame is now at `pc = 1`
  and the step emits no events.
* Both facts are checked by kernel evaluation (`loadStep_C`).

**`mono` is applied twice, with `hFK`/`hno`/`hnew` discharged on these real states:**
1. Across the call entry `sL → c1`, where `sL` is `mainSetupL`'s final state.
2. Across the load `c1 → c2`.

**How the premises are discharged.** Neither step changes the block table, which kernel evaluation
confirms (`c1.2.mem.blocks = sL.mem.blocks`, `c2.2.mem.blocks = c1.2.mem.blocks`). `meta?` reads
only `blocks`, so:
* `FixedKept` holds with `k' = k`;
* `hno` holds because each `.const` block of the new memory is an old block;
* `hnew` holds through its left disjunct, because `μ` is kept (`μ' = μ0`: neither step maps an aid).

The starting instance is `memF3_C_const`. It holds at `sL`, `μ0` maps an aid to `@c`'s
`.const` block, and that aid comes from the constant global `@c` with `g_constant = true`. So the
property carried across the load is not vacuous: `constBlocksGlobal_load_C` also keeps that
`.const` block's witness at `c2`. The mutation on this same state is
`MemF3InitF4ConstExamples.not_constBlocksGlobal_Cm`, where `@c` is not constant and the property
fails. `RelF4WalkConstExamples.mono_needs_hno` shows that `hno`/`hnew` carry content.
-/

namespace Equiv.Whole.ConstBlocksRealExamples

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open LLVM2Lean FVM LLVM2Lean.IR
open Equiv.Ops.MemF3InitF4ConstExamples Equiv.Ops.MemInvInitF4Examples Equiv.Ops.MemF3InitF4Const
open Equiv.Whole.RelF4
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV)
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

/-- `argc_const_f4.ll`'s set-up: `mainSetupL` for `@main` (`i32 (i32, ptr)`), as the main thread. -/
def setupC : M CallTarget := letI : Who := Who.main; Equiv.Sim.L.mainSetupL mC 0 "todo"

/-- The configuration runs `@main` (function 0), block 0, at instruction `n`. -/
def atPc (n : Nat) : MCfg → Bool
  | (.exec (.fn f) _, _) => f.fn == 0 && f.blk == 0 && f.pc == n
  | _ => false

/-- The decidable form of `loadStep_C`. It is evaluated by the kernel. -/
def loadStepB : Bool :=
  match setupC.run o0 St.init with
  | .ret _ (.ok _, sL) =>
    match Exec.run {} mC setupC o0 (fun _ _ _ => ()) 1 () with
    | (.outOfFuel _ c1, _) =>
      match machineT {} mC o0 c1 with
      | .ret [] (.inl c2) => atPc 0 c1 && atPc 1 c2 &&
          decide (c1.2.mem.blocks = sL.mem.blocks) && decide (c2.2.mem.blocks = c1.2.mem.blocks)
      | _ => false
    | _ => false
  | _ => false

/-- `@main`'s block 0, `pc = 0` is a `load i32` from the global `@c` (global 0) (`isLoadC`). -/
def isLoadC : Option Inst → Bool
  | some (.load (.int 32) (.const (.global 0 _)) _ _ _ _ _) => true
  | _ => false

/-- The instruction at `@main`'s block 0, `pc = 0`, is `load i32, ptr @c` (kernel evaluation). -/
theorem inst0_C : isLoadC (mC.funcs[0]!.blocks[0]!.insts)[0]? = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- **The real load step** (kernel evaluation). After the set-up and one machine step, `@main`'s frame
is at `pc = 0`. The next machine step, the `load` of `@c`, emits no events and reaches `pc = 1`.
Neither step changes the block table. -/
theorem loadStep_C : ∃ ys ct sL evs c1 c2, setupC.run o0 St.init = .ret ys (.ok ct, sL) ∧
    Exec.run {} mC setupC o0 (fun _ _ _ => ()) 1 () = (.outOfFuel evs c1, ()) ∧
    machineT {} mC o0 c1 = .ret [] (.inl c2) ∧ atPc 0 c1 = true ∧ atPc 1 c2 = true ∧
    c1.2.mem.blocks = sL.mem.blocks ∧ c2.2.mem.blocks = c1.2.mem.blocks := by
  have h : loadStepB = true := by decide +kernel
  unfold loadStepB at h
  split at h
  · rename_i ys ct sL hs
    split at h
    · rename_i evs c1 u hr
      split at h
      · rename_i c2 hm
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
        exact ⟨ys, ct, sL, evs, c1, c2, hs, by rw [hr], hm, h1, h2, h3, h4⟩
      · cases h
    · cases h
  · cases h

/-- Two memories with the same block table have the same `meta?`. -/
theorem meta?_of_blocks {m m' : Mem} (h : m'.blocks = m.blocks) (b : BlockId) :
    m'.meta? b = m.meta? b := by
  simp only [Mem.meta?, h]

/-- `ConstBlocksGlobal.mono` at a step that keeps the block table and `μ`: every premise is
discharged from `m'.blocks = m.blocks`. -/
theorem mono_sameBlocks {q : mcfg dtyp} {μ : Equiv.Bridge.MemMap} {m m' : Mem}
    {genv : Vellvm.Semantics.Handlers.Global.global_env} (hb : m'.blocks = m.blocks)
    (h : ConstBlocksGlobal q μ m genv) : ConstBlocksGlobal q μ m' genv :=
  ConstBlocksGlobal.mono (μ := μ) (μ' := μ)
    (fun b k hk => ⟨k, by rw [meta?_of_blocks hb]; exact hk, rfl⟩)
    (fun b k' hk' _ => by rw [meta?_of_blocks hb] at hk'; simp [hk'])
    (fun _ _ he => .inl he) h

/-- **`ConstBlocksGlobal` across the real load of `@c`**.
On `argc_const_f4.ll`'s zero-oracle run, `memF3_C_const`'s `ConstBlocksGlobalE` at `mainSetupL`'s
state `sL` gives `RelF4.ConstBlocksGlobal` there. `ConstBlocksGlobal.mono` carries it across the
call entry to `c1` (`@main` at `load i32, ptr @c`) and across the load to `c2` (`pc = 1`). In each
application, `hFK`, `hno` and `hnew` are discharged on the evaluated states. At `c2`, `μ0` still maps an
aid to a `.const` block, so the conclusion is not vacuous. -/
theorem constBlocksGlobal_load_C : ∃ (s0 : Vellvm.Semantics.InterpretationStack.FusedS) (ys : List Event)
    (ct : CallTarget) (sL : St) (μ0 : Equiv.Bridge.MemMap) (evs : Array Event) (c1 c2 : MCfg),
    setupC.run o0 St.init = .ret ys (.ok ct, sL) ∧
    Exec.run {} mC setupC o0 (fun _ _ _ => ()) 1 () = (.outOfFuel evs c1, ()) ∧
    machineT {} mC o0 c1 = .ret [] (.inl c2) ∧ atPc 0 c1 = true ∧ atPc 1 c2 = true ∧
    ConstBlocksGlobal qC μ0 sL.mem s0.2.2 ∧ ConstBlocksGlobal qC μ0 c1.2.mem s0.2.2 ∧
    ConstBlocksGlobal qC μ0 c2.2.mem s0.2.2 ∧
    (∃ aid b r k, μ0.ι.blockOf aid = some (b, r) ∧ c2.2.mem.meta? b = some k ∧ k.kind = .const) := by
  obtain ⟨s0, pl, sL, μ0, -, hrun, -, -, hK, ⟨aid, b, r, k, hb, hk, hc⟩, -⟩ := memF3_C_const
  obtain ⟨ys, ct, sL', evs, c1, c2, hs, hr, hm, h0, h1, hb1, hb2⟩ := loadStep_C
  have hs' : setupC.run o0 St.init = _ := hrun
  rw [hs] at hs'
  simp only [T.ret.injEq, Prod.mk.injEq, Except.ok.injEq] at hs'
  obtain ⟨hys, -, hsL⟩ := hs'
  subst hys
  obtain rfl : sL = sL' := hsL.symm
  have hK0 : ConstBlocksGlobal qC μ0 sL.mem s0.2.2 := hK
  have hK1 := mono_sameBlocks hb1 hK0
  have hK2 := mono_sameBlocks hb2 hK1
  refine ⟨s0, [], ct, sL, μ0, evs, c1, c2, hs, hr, hm, h0, h1, hK0, hK1, hK2,
    aid, b, r, k, hb, ?_, hc⟩
  rw [meta?_of_blocks hb2, meta?_of_blocks hb1]; exact hk

end Equiv.Whole.ConstBlocksRealExamples
