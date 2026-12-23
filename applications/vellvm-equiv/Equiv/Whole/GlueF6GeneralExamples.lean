import Equiv.Whole.GlueF6General
import Equiv.Whole.EntryF6Examples

/-!
# Rule-6 instances of `GlueF6General`'s narrowed entry statements

Program: `entry_f4_ptrinit.ll` (`@g = global i32 7`, `@p = global ptr @g`), the pointer-global probe
`PB`/`mB`. It is `InF6` (`EntryF6Examples.inF6_PB`) and `CorrP PB mB`
(`MemInvInitF4ModExamples.corrP_PB`). These are the premises of `NoStack6Main0Stmt` and
`Argc6BlocksStmt`, and `NoPtrGlob6` fails on it, so it lies outside the NoPtrGlob6 headline's scope.

* **`NoStack6Main0Stmt`** (`noStack6Main0_PB_o0`): `initModule mB` runs from the empty memory at the
  zero oracle with an empty log, and the memory it returns has no stack block.
  **Mutation** (`not_noStack_alloca`): one `alloca` in a pushed frame makes a stack block, which
  `NoStack` rejects.
* **`Argc6BlocksStmt`** (`argc6Blocks_PB_o0`): `mainSetupL mB 0` runs at the zero oracle with an
  empty log and returns `argc = 1` and an `argv` pointer `pl`. At that point `pl`'s block exists and
  is a live, visible global block, `pl` is untagged, and the memory has no stack block.
  **Mutation** (`not_argc6Blocks_initOnly`): in `initModule mB`'s memory, before `argvSetupL`, `pl`'s
  block does not exist, so the first conjunct fails there.

Each fact about a concrete run is decided by kernel evaluation (`decide +kernel`), as in
`MemInvInitF6LExamples.initModule_PB_o0`.
Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace Equiv.Whole.GlueF6GeneralExamples

open LLVM2Lean FVM LLVM2Lean.IR
open Equiv.Ops.MemInvInitF4ModExamples (PB mB corrP_PB)
open Equiv.Ops.MemInvInitMain (NoStack)

/-- The zero oracle. -/
def o0 : Orc := ⟨fun _ => 0, fun _ => 0⟩

/-- The Boolean form of `NoStack`: no block's kind is `stack`. -/
def noStackB (m : Mem) : Bool := m.blocks.all fun (k : BlockMeta) => !decide (k.kind = Kind.stack)

theorem noStack_of_noStackB {m : Mem} (h : noStackB m = true) : NoStack m := by
  intro b k hk hks
  have := Array.all_eq_true'.1 h k (Array.mem_of_getElem? hk)
  simp [hks] at this

/-! ## `NoStack6Main0Stmt` -/

/-- The run of `initModule mB` from the empty memory at the zero oracle, as `main`. -/
def runInit :=
  haveI : Who := Who.main
  (initModule mB : M Unit).run o0 { mem := Mem.empty }

/-- **Instance**: the premises of `NoStack6Main0Stmt` hold at `PB`/`mB`, and the run of `initModule mB`
at the zero oracle returns a memory with no stack block. -/
theorem noStack6Main0_PB_o0 : Equiv.Fragment.InF6 PB ∧ Equiv.Corr.CorrP PB mB ∧
    ∃ s1 : St, (haveI : Who := Who.main
      (initModule mB : M Unit).run o0 { mem := Mem.empty } = .ret [] (.ok (), s1)) ∧
      NoStack s1.mem := by
  refine ⟨Equiv.Whole.EntryF6Examples.inF6_PB, corrP_PB, ?_⟩
  have h : (match (haveI : Who := Who.main
      (initModule mB : M Unit).run o0 { mem := Mem.empty }) with
      | .ret [] (.ok (), s) => noStackB s.mem | _ => false) = true := by decide +kernel
  split at h
  · rename_i s heq; exact ⟨s, heq, noStack_of_noStackB h⟩
  · cases h

/-- **Mutation**: an `alloca` in a pushed frame makes a stack block, so `NoStack` fails. -/
theorem not_noStack_alloca : ∃ p m', Mem.empty.pushFrame.alloca 4 4 false 64 = .ok (p, m') ∧
    ¬ NoStack m' := by
  have h : (match Mem.empty.pushFrame.alloca 4 4 false 64 with
      | .ok (p, m') => (m'.meta? p.blk).any fun (k : BlockMeta) => decide (k.kind = Kind.stack)
      | _ => false) = true := by decide +kernel
  split at h
  · rename_i p m' heq
    refine ⟨p, m', heq, fun hns => ?_⟩
    cases hk : m'.meta? p.blk with
    | none => simp [hk] at h
    | some k =>
      simp only [hk, Option.any_some, decide_eq_true_eq] at h
      exact hns _ _ hk h
  · cases h

/-! ## `Argc6BlocksStmt` -/

/-- The Boolean form of `Argc6BlocksStmt`'s conclusion at `pl`. -/
def argcBlocksB (m : Mem) (pl : Ptr) : Bool :=
  ((m.meta? pl.blk).any fun (k : BlockMeta) => decide (k.kind = Kind.global) &&
      decide (k.live = Live.alive) && !k.hidden) &&
    decide (pl.tags = []) && noStackB m

/-- **Instance**: the premises of `Argc6BlocksStmt` hold at `PB`/`mB`, and the run of `mainSetupL mB 0` at
the zero oracle returns `argc = 1` and an `argv` pointer whose block is a live, visible global block,
untagged, in a memory with no stack block. -/
theorem argc6Blocks_PB_o0 : Equiv.Fragment.InF6 PB ∧ Equiv.Corr.CorrP PB mB ∧
    ∃ (pl : Ptr) (s1 : St),
      (Equiv.Sim.L.mainSetupL mB 0 "todo" : M CallTarget).run o0 St.init =
        .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, s1) ∧
      (s1.mem.meta? pl.blk).isSome = true ∧
      (∀ k, s1.mem.meta? pl.blk = some k → k.kind = .global) ∧
      (∀ k, s1.mem.meta? pl.blk = some k → k.live = .alive ∧ k.hidden = false) ∧
      pl.tags = [] ∧ NoStack s1.mem := by
  refine ⟨Equiv.Whole.EntryF6Examples.inF6_PB, corrP_PB, ?_⟩
  have h : (match (Equiv.Sim.L.mainSetupL mB 0 "todo" : M CallTarget).run o0 St.init with
      | .ret [] (.ok ⟨.fn 0, [.int 32 (.val v), .ptr (.val pl)], [], fa⟩, s) =>
          decide (v = 1) && decide (fa = {}) && argcBlocksB s.mem pl
      | _ => false) = true := by decide +kernel
  split at h
  · rename_i v pl fa s heq
    simp only [argcBlocksB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, rfl⟩, ⟨hk, htag⟩, hns⟩ := h
    refine ⟨pl, s, heq, ?_, ?_, ?_, htag, noStack_of_noStackB hns⟩
    · cases hm : s.mem.meta? pl.blk with
      | none => simp [hm] at hk
      | some _ => rfl
    · intro k hm; simp only [hm, Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at hk
      exact hk.1.1
    · intro k hm; simp only [hm, Option.any_some, Bool.and_eq_true, decide_eq_true_eq,
        Bool.not_eq_true'] at hk
      exact ⟨hk.1.2, hk.2⟩
  · cases h

/-- **Mutation**: `initModule mB`'s memory, before `argvSetupL`, has no block at the instance's `argv`
block, so `Argc6BlocksStmt`'s first conjunct fails there. -/
theorem not_argc6Blocks_initOnly : ∃ (pl : Ptr) (s1 sI : St),
    (Equiv.Sim.L.mainSetupL mB 0 "todo" : M CallTarget).run o0 St.init =
      .ret [] (.ok ⟨.fn 0, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, s1) ∧
    runInit = .ret [] (.ok (), sI) ∧
    ¬ (sI.mem.meta? pl.blk).isSome = true := by
  have h : (match (Equiv.Sim.L.mainSetupL mB 0 "todo" : M CallTarget).run o0 St.init, runInit with
      | .ret [] (.ok ⟨.fn 0, [.int 32 (.val v), .ptr (.val pl)], [], fa⟩, _), .ret [] (.ok (), sI) =>
          decide (v = 1) && decide (fa = {}) && !(sI.mem.meta? pl.blk).isSome
      | _, _ => false) = true := by decide +kernel
  split at h
  · rename_i v pl fa s sI heq1 heq2
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    obtain ⟨⟨rfl, rfl⟩, hn⟩ := h
    exact ⟨pl, s, sI, heq1, heq2, by simp [hn]⟩
  · cases h

end Equiv.Whole.GlueF6GeneralExamples
