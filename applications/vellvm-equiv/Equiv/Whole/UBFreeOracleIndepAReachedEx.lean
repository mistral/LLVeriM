import Equiv.Whole.UBFreeOracleIndepAStackExamples
import Equiv.Whole.UBFreeOracleIndepAAuxGlobStep
import Equiv.Whole.UBFreeOracleIndepAMemJ
import Equiv.Whole.FnF4PtrLocalProofExamples
import Equiv.Whole.ExamplesRunF4

/-!
# Reached rule-6 instances for `.A`

Each instance below is a *reached* configuration, not a synthetic one (`Mem.empty`, a hand-built
memory). It is a configuration that `ReachL` reaches on a corpus program at the zero oracle, found
by a kernel run (`decide +kernel`) of the set-up and `k` machine steps (`reachB`, `reach_of_reachB`),
in the style of `UBFreeOracleIndepAStackExamples`'s `resumeF4_global`.

| instance | program, steps | what it shows |
|---|---|---|
| `memJ4_dead_reached` | `fn_call_ptr_local.ll`, 12 | after `@main`'s `alloca` and its `ret`: `MemJ4 []`, block 7 is a dead stack block, so not `AllAlive` and not `MemJ`; the configuration is a value returned to the start frame only, so no function frame's register can name block 7 |
| `globFnStep_global_reached` | `putsglobal.ll`, 1 | at the `call @puts(ptr @s)` step (the call arm's premise shape): a reached `.exec (.fn fr) st` with `Mem.Wf` (`GlobFnStepCase`'s premises), its `fnStep` run returns `.ok`, `MemGlobKeep` holds of it (kernel check), and global `@s`'s block is live and unowned before and after |
| `globFnStep_alloca_reached` | `fn_call_ptr_local.ll`, 1 | the same premise shape at `@main`'s `alloca`: the step adds a block owned by `@main`'s memory frame, and `MemGlobKeep` holds across it |
| `globFnStep_store_reached` | `global_rw.ll`, 3 | both at once: the step is `store i32 %y, ptr @g`, which writes global `@g`'s block (byte 0 goes from 5 to 15), and `@g`'s block is live and unowned before and after, with `MemGlobKeep` across it |
| `globInit_global_reached` | `putsglobal.ll`, 0 | `globInitCase` applied at the first `.call` (`ReachL.start`); `init` pushes `@main`'s memory frame, and the `MemGlobKeep` it gives keeps `@s`'s live, unowned block so |

The `globFnStep_*_reached` instances are instances of `GlobFnStepCase`'s premise shape and
conclusion, not uses of that case: their `MemGlobKeep` is decided by `globKeepB`, so this file does
not depend on the proof of `GlobFnStepCase`.

This file is a leaf: nothing imports it but `Equiv.lean`, so it is outside `AFinal`'s dependency path.
Standard axioms only; no `sorry`, no `native_decide`.
-/

namespace Equiv.Whole.UBFreeOracleIndepAReachedEx

open LLVM2Lean FVM LLVM2Lean.IR Equiv.Whole
open Equiv.Whole.UBFreeOracleIndepB (NotFrag AllAlive MemJ)
open Equiv.Whole.UBFreeOracleIndepAMemJ (MemJ4 memJ_iff)
open Equiv.Whole.UBFreeOracleIndepAFrame (BlkLive)
open Equiv.Whole.UBFreeOracleIndepAAux (MemGlobKeep globInitCase wf_of_reach_F4)
open Equiv.Whole.UBFreeOracleIndepAReach (InSetting)
open Equiv.Whole.UBFreeOracleIndepAStackExamples (stepsK reach_stepsK)

set_option autoImplicit false

/-! ## Reached by a kernel run -/

/-- `true` when the set-up and `k` machine steps reach a configuration that satisfies `P`. -/
def reachB (m : Module) (f : FnId) (args : M (List Val)) (o : Orc) (k : Nat) (P : MCfg → Bool) :
    Bool :=
  match (mainSetupG m f args).run o St.init with
  | .ret _ (.ok c, s) =>
    match stepsK m o k (.call c rootStack, s) with
    | some x => P x
    | none => false
  | _ => false

theorem reach_of_reachB {m : Module} {f : FnId} {args : M (List Val)} {o : Orc} {k : Nat}
    {P : MCfg → Bool} (h : reachB m f args o k P = true) : ∃ x, ReachL m f args o x ∧ P x = true := by
  unfold reachB at h
  split at h
  · rename_i l c s hr
    split at h
    · rename_i x hk
      exact ⟨x, reach_stepsK k (.start hr) hk, h⟩
    · cases h
  · cases h

/-! ## Decidable checks -/

/-- No byte of the store is a pointer fragment. -/
def noFragB (mm : Mem) : Bool :=
  mm.contents.toList.all fun e => match e.2 with
    | .frag .. => false
    | _ => true

theorem noFrag_of_B {mm : Mem} (h : noFragB mm = true) :
    ∀ b : BlockId, ∀ o, NotFrag (mm.byteAt b o) := by
  intro b o
  unfold Mem.byteAt
  rw [Std.ExtTreeMap.getD_eq_getD_getElem?]
  cases hv : mm.contents[(b, o)]? with
  | none => simp [Byte.poison, NotFrag]
  | some v =>
    have hm := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.2 hv
    have := List.all_eq_true.1 h _ hm
    simp only [Option.getD_some]
    cases v <;> simp_all [NotFrag]

/-- Block `b` exists and is not dead (`BlkLive`). -/
def liveB (mm : Mem) (b : BlockId) : Bool :=
  match mm.meta? b with
  | some k => decide (k.live ≠ .dead)
  | none => false

theorem blkLive_iff (mm : Mem) (b : BlockId) : BlkLive mm b ↔ liveB mm b = true := by
  unfold BlkLive liveB
  cases mm.meta? b <;> simp

/-- No memory frame owns block `b`. -/
def unownedB (mm : Mem) (b : BlockId) : Bool := mm.frames.all fun fr => !(fr.blks.contains b)

theorem unowned_iff (mm : Mem) (b : BlockId) :
    (∀ fr ∈ mm.frames, b ∉ fr.blks) ↔ unownedB mm b = true := by
  unfold unownedB
  simp [List.all_eq_true]

/-- `MemGlobKeep`, checked block by block (a `BlkLive` block is below `blocks.size`). -/
def globKeepB (mm mm' : Mem) : Bool :=
  (List.range mm.blocks.size).all fun b =>
    !(liveB mm b && unownedB mm b) || (liveB mm' b && unownedB mm' b)

theorem memGlobKeep_of_B {mm mm' : Mem} (h : globKeepB mm mm' = true) : MemGlobKeep mm mm' := by
  intro b hl hu
  have hb : b < mm.blocks.size := by
    obtain ⟨k, hk, _⟩ := hl
    exact Mem.meta?_lt hk
  have := List.all_eq_true.1 h b (List.mem_range.2 hb)
  rw [blkLive_iff] at hl ⊢
  rw [unowned_iff] at hu ⊢
  simp only [hl, hu, Bool.and_self, Bool.not_true, Bool.false_or, Bool.and_eq_true] at this
  exact this

/-- Global `g`'s block is live and owned by no memory frame. -/
def globLiveB (s : St) (g : Nat) : Bool :=
  match s.addrs.globals[g]? with
  | some q => liveB s.mem q.blk && unownedB s.mem q.blk
  | none => false

theorem globLive_of_B {s : St} {g : Nat} (h : globLiveB s g = true) :
    ∃ q, s.addrs.globals[g]? = some q ∧ BlkLive s.mem q.blk ∧ ∀ fr ∈ s.mem.frames, q.blk ∉ fr.blks := by
  unfold globLiveB at h
  split at h
  · rename_i q hq
    rw [Bool.and_eq_true] at h
    exact ⟨q, hq, (blkLive_iff _ _).2 h.1, (unowned_iff _ _).2 h.2⟩
  · cases h

/-- Block `b` exists, is a stack block and is dead. -/
def deadStackB (mm : Mem) (b : BlockId) : Bool :=
  match mm.meta? b with
  | some k => decide (k.kind = .stack) && decide (k.live = .dead)
  | none => false

theorem deadStack_of_B {mm : Mem} {b : BlockId} (h : deadStackB mm b = true) :
    ∃ k, mm.meta? b = some k ∧ k.kind = .stack ∧ k.live = .dead := by
  unfold deadStackB at h
  split at h
  · rename_i k hk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨k, hk, h⟩
  · cases h

/-! ## 1. `MemJ4` at a reached memory with a dead stack block -/

section Local
open Equiv.Whole.FnF4PtrLocalExamples (localM)
open Equiv.Whole.FnF4PtrLocalProofExamples (setting_local start_local)

theorem inSetting_local : InSetting localM 2 (pure []) Orc.zero :=
  ⟨_, _, setting_local, start_local, libOk_zero _ _⟩

/-- A value of type `i32` returned to the start frame alone, in a memory without fragments whose
block 7 is a dead stack block. -/
def deadRetB : MCfg → Bool
  | (.ret (.ret (.int 32 _)) [.env _], s) => noFragB s.mem && deadStackB s.mem 7
  | _ => false

/-- The set-up and 12 steps of `fn_call_ptr_local.ll`: `@main`'s `alloca` (block 7), the store,
the call of `@wr9` and its return, the load, the add and `@main`'s `ret`, which ends block 7. -/
theorem deadRet_local : reachB localM 2 (pure []) Orc.zero 12 deadRetB = true := by
  decide +kernel

/-- **Reached instance** (`MemJ4` with a dead block). After `@main`'s `alloca` and its return,
the reached memory is `MemJ4 []`, its block 7 is a dead stack block, so it is neither `AllAlive`
nor `MemJ []`. The configuration is `@main`'s `i32` result returned to the start frame, the only
frame left, so no function frame's register can hold a pointer into block 7. -/
theorem memJ4_dead_reached : ∃ (x : MCfg), ReachL localM 2 (pure []) Orc.zero x ∧
    (∃ r e, x.1 = .ret (.ret (.int 32 r)) [.env e]) ∧
    MemJ4 [] x.2.mem ∧ (∃ k, x.2.mem.meta? 7 = some k ∧ k.kind = .stack ∧ k.live = .dead) ∧
    ¬ AllAlive x.2.mem ∧ ¬ MemJ [] x.2.mem := by
  obtain ⟨x, hx, hP⟩ := reach_of_reachB deadRet_local
  unfold deadRetB at hP
  split at hP
  · rename_i _ r e s
    rw [Bool.and_eq_true] at hP
    have hW := wf_of_reach_F4 UBFreeOracleIndepAStack.resumeF4_of_reach _ _ _ _ inSetting_local _ hx
    have hJ : MemJ4 [] s.mem := ⟨hW.placed, fun b _ o => noFrag_of_B hP.1 b o⟩
    obtain ⟨k, hk, hks, hkd⟩ := deadStack_of_B hP.2
    have hA : ¬ AllAlive s.mem := fun h => by
      have := h 7 k hk (by decide)
      rw [hkd] at this
      cases this
    exact ⟨_, hx, ⟨r, e, rfl⟩, hJ, ⟨k, hk, hks, hkd⟩, hA, fun h => hA ((memJ_iff _ _).1 h).2.1⟩
  · cases hP

end Local

/-! ## 2. A reached `fnStep` in a memory with a global -/

section FnStepGlobal
open Equiv.Whole.PutsF4Examples (globalM)

theorem inSetting_global0 : InSetting globalM 0 (pure []) Orc.zero :=
  UBFreeOracleIndepAAuxGlobExamples.inSetting_global _ (libOk_zero _ _)

/-- A function frame whose `fnStep` returns `.ok`, keeps the globals' blocks (`globKeepB`), and
global 0's block is live and unowned before and after it. -/
def fnStepKeepB : MCfg → Bool
  | (.exec (.fn fr) _, s) =>
    match (haveI : Who := Who.main; (fnStep {} globalM fr : M StepRes)).run Orc.zero s with
    | .ret _ (.ok _, s') => globKeepB s.mem s'.mem && globLiveB s 0 && globLiveB s' 0
    | _ => false
  | _ => false

/-- The set-up and one step of `putsglobal.ll` (`@main`'s frame pushed), then its `fnStep` (the
`call @puts(ptr @s)`). -/
theorem fnStepKeep_global : reachB globalM 0 (pure []) Orc.zero 1 fnStepKeepB = true := by
  decide +kernel

/-- **Reached instance** of `GlobFnStepCase`'s premises and conclusion: a reached
`.exec (.fn fr) st` of `putsglobal.ll` with a well-formed memory, the `.ok` run of its `fnStep`,
and `MemGlobKeep` across it, in a memory where global `@s`'s block is live and owned by no frame,
before and after. -/
theorem globFnStep_global_reached : ∃ (fr : FnFrame) (st : List CallFrame) (s : St) (l : List Event)
    (y : StepRes) (s' : St),
    ReachL globalM 0 (pure []) Orc.zero (.exec (.fn fr) st, s) ∧ s.mem.Wf ∧
    (haveI : Who := Who.main; (fnStep {} globalM fr : M StepRes)).run Orc.zero s = .ret l (.ok y, s') ∧
    MemGlobKeep s.mem s'.mem ∧
    (∃ q, s.addrs.globals[0]? = some q ∧ BlkLive s.mem q.blk ∧ ∀ fr ∈ s.mem.frames, q.blk ∉ fr.blks) ∧
    (∃ q, s'.addrs.globals[0]? = some q ∧ BlkLive s'.mem q.blk ∧
      ∀ fr ∈ s'.mem.frames, q.blk ∉ fr.blks) := by
  obtain ⟨x, hx, hP⟩ := reach_of_reachB fnStepKeep_global
  unfold fnStepKeepB at hP
  split at hP
  · rename_i _ fr st s
    split at hP
    · rename_i l y s' hr
      simp only [Bool.and_eq_true] at hP
      exact ⟨fr, st, s, l, y, s', hx,
        wf_of_reach_F4 UBFreeOracleIndepAStack.resumeF4_of_reach _ _ _ _ inSetting_global0 _ hx,
        hr, memGlobKeep_of_B hP.1.1, globLive_of_B hP.1.2, globLive_of_B hP.2⟩
    · cases hP
  · cases hP

end FnStepGlobal

/-! ### The same premise shape at an `alloca` (the step that changes the memory) -/

section Alloca
open Equiv.Whole.FnF4PtrLocalExamples (localM)

/-- A function frame whose `fnStep` returns `.ok`, adds one block, which the innermost memory
frame owns, and keeps the globals' blocks (`globKeepB`). -/
def allocaKeepB : MCfg → Bool
  | (.exec (.fn fr) _, s) =>
    match (haveI : Who := Who.main; (fnStep {} localM fr : M StepRes)).run Orc.zero s with
    | .ret _ (.ok _, s') => globKeepB s.mem s'.mem &&
        decide (s'.mem.blocks.size = s.mem.blocks.size + 1) &&
        (match s'.mem.frames with
         | fr' :: _ => fr'.blks.contains s.mem.blocks.size
         | [] => false)
    | _ => false
  | _ => false

/-- The set-up and one step of `fn_call_ptr_local.ll` (`@main`'s frame pushed), then its `fnStep`
(`%p = alloca i32`). -/
theorem allocaKeep_local : reachB localM 2 (pure []) Orc.zero 1 allocaKeepB = true := by
  decide +kernel

/-- **Reached instance** of `GlobFnStepCase`'s premise shape at a step that writes the memory:
`@main`'s `alloca` adds block `s.mem.blocks.size`, owned by `@main`'s memory frame, and
`MemGlobKeep` holds across it. -/
theorem globFnStep_alloca_reached : ∃ (fr : FnFrame) (st : List CallFrame) (s : St)
    (l : List Event) (y : StepRes) (s' : St),
    ReachL localM 2 (pure []) Orc.zero (.exec (.fn fr) st, s) ∧ s.mem.Wf ∧
    (haveI : Who := Who.main; (fnStep {} localM fr : M StepRes)).run Orc.zero s = .ret l (.ok y, s') ∧
    MemGlobKeep s.mem s'.mem ∧ s'.mem.blocks.size = s.mem.blocks.size + 1 ∧
    ∃ fr' frs, s'.mem.frames = fr' :: frs ∧ s.mem.blocks.size ∈ fr'.blks := by
  obtain ⟨x, hx, hP⟩ := reach_of_reachB allocaKeep_local
  unfold allocaKeepB at hP
  split at hP
  · rename_i _ fr st s
    split at hP
    · rename_i l y s' hr
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hP
      obtain ⟨⟨hK, hn⟩, hF⟩ := hP
      split at hF
      · rename_i fr' frs hfr
        exact ⟨fr, st, s, l, y, s', hx,
          wf_of_reach_F4 UBFreeOracleIndepAStack.resumeF4_of_reach _ _ _ _ inSetting_local _ hx,
          hr, memGlobKeep_of_B hK, hn, fr', frs, hfr, List.contains_iff_mem.1 hF⟩
      · cases hF
    · cases hP
  · cases hP

end Alloca

/-! ### A step that writes a global's block -/

section Store
open Equiv.Whole.ExamplesRunF4 (F4_global_rwM F4_global_rwP inF4_F4_global_rw corrP_F4_global_rw
  fileOk_F4_global_rw start_F4_global_rw argc_F4_global_rw)

theorem inSetting_rw : InSetting F4_global_rwM 0 (pure []) Orc.zero :=
  ⟨F4_global_rwP, "global_rw.ll",
    ⟨inF4_F4_global_rw, by decide +kernel, corrP_F4_global_rw, fileOk_F4_global_rw,
      argc_F4_global_rw⟩, start_F4_global_rw, libOk_zero _ _⟩

/-- A function frame whose `fnStep` returns `.ok`, keeps the globals' blocks (`globKeepB`), leaves
global 0's block live and unowned before and after, and changes its byte 0. -/
def storeKeepB : MCfg → Bool
  | (.exec (.fn fr) _, s) =>
    match (haveI : Who := Who.main; (fnStep {} F4_global_rwM fr : M StepRes)).run Orc.zero s with
    | .ret _ (.ok _, s') => globKeepB s.mem s'.mem && globLiveB s 0 && globLiveB s' 0 &&
        (match s.addrs.globals[0]? with
         | some q => decide (s.mem.byteAt q.blk 0 ≠ s'.mem.byteAt q.blk 0)
         | none => false)
    | _ => false
  | _ => false

/-- The set-up and three steps of `global_rw.ll`, then its `fnStep` (`store i32 %y, ptr @g`). -/
theorem storeKeep_rw : reachB F4_global_rwM 0 (pure []) Orc.zero 3 storeKeepB = true := by
  decide +kernel

/-- **Reached instance** of `GlobFnStepCase`'s premise shape at a step that writes a global: the
`store` to `@g` changes a byte of `@g`'s block, which is live and owned by no memory frame before
and after, and `MemGlobKeep` holds across it. -/
theorem globFnStep_store_reached : ∃ (fr : FnFrame) (st : List CallFrame) (s : St)
    (l : List Event) (y : StepRes) (s' : St),
    ReachL F4_global_rwM 0 (pure []) Orc.zero (.exec (.fn fr) st, s) ∧ s.mem.Wf ∧
    (haveI : Who := Who.main; (fnStep {} F4_global_rwM fr : M StepRes)).run Orc.zero s =
      .ret l (.ok y, s') ∧
    MemGlobKeep s.mem s'.mem ∧
    ∃ q, s.addrs.globals[0]? = some q ∧ s.mem.byteAt q.blk 0 ≠ s'.mem.byteAt q.blk 0 ∧
      BlkLive s.mem q.blk ∧ (∀ fr ∈ s.mem.frames, q.blk ∉ fr.blks) ∧
      BlkLive s'.mem q.blk ∧ ∀ fr ∈ s'.mem.frames, q.blk ∉ fr.blks := by
  obtain ⟨x, hx, hP⟩ := reach_of_reachB storeKeep_rw
  unfold storeKeepB at hP
  split at hP
  · rename_i _ fr st s
    split at hP
    · rename_i l y s' hr
      simp only [Bool.and_eq_true] at hP
      obtain ⟨⟨⟨hK, hG⟩, hG'⟩, hB⟩ := hP
      obtain ⟨q, hq, hl, hu⟩ := globLive_of_B hG
      obtain ⟨q', hq', hl', hu'⟩ := globLive_of_B hG'
      rw [hq] at hB
      simp only [decide_eq_true_eq] at hB
      refine ⟨fr, st, s, l, y, s', hx,
        wf_of_reach_F4 UBFreeOracleIndepAStack.resumeF4_of_reach _ _ _ _ inSetting_rw _ hx,
        hr, memGlobKeep_of_B hK, q, hq, hB, hl, hu, ?_⟩
      exact (memGlobKeep_of_B hK) q.blk hl hu
    · cases hP
  · cases hP

end Store

section Init
open Equiv.Whole.PutsF4Examples (globalM)

/-! ## 3. `globInitCase` at a reached `.call` -/

/-- The first `.call`: `init` returns `.ok`, pushes one memory frame, and global 0's block is live
and unowned before it. -/
def initPushB : MCfg → Bool
  | (.call c _, s) =>
    match (haveI : Who := Who.main; (init {} globalM c : M CallFrame)).run Orc.zero s with
    | .ret _ (.ok _, s') => globLiveB s 0 && decide (s'.mem.frames.length = s.mem.frames.length + 1)
    | _ => false
  | _ => false

theorem initPush_global : reachB globalM 0 (pure []) Orc.zero 0 initPushB = true := by
  decide +kernel

/-- **Reached instance of `globInitCase`**: at `putsglobal.ll`'s first `.call` (the set-up's, by
`ReachL.start`), `init` pushes `@main`'s memory frame, and `globInitCase` gives `MemGlobKeep`
across it, which keeps global `@s`'s live, unowned block live and unowned. -/
theorem globInit_global_reached : ∃ (c : CallTarget) (st : List CallFrame) (s : St) (l : List Event)
    (fr : CallFrame) (s' : St),
    ReachL globalM 0 (pure []) Orc.zero (.call c st, s) ∧
    (haveI : Who := Who.main; (init {} globalM c : M CallFrame)).run Orc.zero s = .ret l (.ok fr, s') ∧
    s'.mem.frames.length = s.mem.frames.length + 1 ∧ MemGlobKeep s.mem s'.mem ∧
    ∃ q, s.addrs.globals[0]? = some q ∧ BlkLive s.mem q.blk ∧ (∀ fr ∈ s.mem.frames, q.blk ∉ fr.blks) ∧
      BlkLive s'.mem q.blk ∧ ∀ fr ∈ s'.mem.frames, q.blk ∉ fr.blks := by
  obtain ⟨x, hx, hP⟩ := reach_of_reachB initPush_global
  unfold initPushB at hP
  split at hP
  · rename_i _ c st s
    split at hP
    · rename_i l fr s' hr
      rw [Bool.and_eq_true, decide_eq_true_eq] at hP
      have hW := wf_of_reach_F4 UBFreeOracleIndepAStack.resumeF4_of_reach _ _ _ _ inSetting_global0 _ hx
      have hK : MemGlobKeep s.mem s'.mem :=
        globInitCase _ _ _ _ inSetting_global0 c st s hx hW l fr s' hr
      obtain ⟨q, hq, hl, hu⟩ := globLive_of_B hP.1
      exact ⟨c, st, s, l, fr, s', hx, hr, hP.2, hK, q, hq, hl, hu, hK q.blk hl hu⟩
    · cases hP
  · cases hP

end Init

end Equiv.Whole.UBFreeOracleIndepAReachedEx
