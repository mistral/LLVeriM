import Equiv.Whole.UBFreeOracleIndepAAuxGlobStep
import Equiv.Whole.UBFreeOracleIndepAFnStep

/-!
# `GlobFnStepCase` split by `fnStep` arm

`GlobFnStepCase` (`UBFreeOracleIndepAAuxGlobMem`) is the last open case of `GlobMemStep`:
one `fnStep` keeps every block that is live and owned by no frame (`MemGlobKeep`).

`GlobFnStepAt P` is `GlobFnStepCase` with one more premise: the frame's current instruction
`b.insts[fr.pc]?` and its block's terminator `b.term` satisfy `P`. It mirrors `UBFreeOracleIndepAEnvAvoid`'s
`FnStepAt`. The arm Props are its instances, one per `fnStep` arm:

| arm Prop | `P` |
|---|---|
| `GlobFnStepCallCase` | a call (defined, declared or intrinsic callee) |
| `GlobFnStepAllocaCase` | an `alloca` |
| `GlobFnStepStoreCase` | a store |
| `GlobFnStepLoadCase` | a load |
| `GlobFnStepOpCase` | any other instruction |
| `GlobFnStepJumpCase` | no instruction; `br`/`condBr`/`switch`/`unreachable` |
| `GlobFnStepRetCase` | no instruction; `ret` |

`globFnStepCase_of` reassembles `GlobFnStepCase` from the seven arms. The terminators `invoke`,
`resume` and `indirectbr` are outside F4 (`termL4`), which `InSetting` gives through
`inF4L_of_setting` and `blockL4_of`.

**Circularity.** `GlobMemStep` is a premise of `UBFreeOracleIndepAAux`'s `auxReach_stmt`, which `invOwn4_stmt` and
`BeginCallOwnCase`'s proof (`beginCallOwnCase_of`) consume. So the arm proofs must not use
`auxReach_stmt`, `invOwn4_stmt` or anything derived from them (in particular `hρ`/`hG` register
ownership facts at reached states).

**Status:** `globFnStepCase_of` is proved, with no `sorry`. The call, `alloca` and store arms are
proved in `UBFreeOracleIndepAAuxGlobFnStepMem.lean` (`globMemStep_of_rest`); the other four arm
Props are named hypotheses here.
-/

namespace Equiv.Whole.UBFreeOracleIndepAAux

open LLVM2Lean FVM LLVM2Lean.IR Equiv.Whole Equiv.Whole.UBFreeOracleIndepARoute
open Equiv.Whole.UBFreeOracleIndepAReach FVM.SemM

set_option autoImplicit false

/-- **`GlobFnStepCase` restricted to the frames whose current instruction (or, past the last
instruction, terminator) satisfies `P`**: `GlobFnStepCase` with one more premise, that the current
instruction `b.insts[fr.pc]?` and the terminator `b.term` of the frame's block satisfy `P`. -/
def GlobFnStepAt (P : Option Inst → Term → Prop) : Prop :=
  ∀ m f args o, InSetting m f args o →
    ∀ fr st s, ReachL m f args o (.exec (.fn fr) st, s) → s.mem.Wf →
      (∀ fn b, m.funcs[fr.fn]? = some fn → fn.blocks[fr.blk]? = some b → P b.insts[fr.pc]? b.term) →
      ∀ l y s', (haveI : Who := Who.main; (fnStep {} m fr : M StepRes)).run o s = .ret l (.ok y, s') →
        MemGlobKeep s.mem s'.mem

/-- Arm: a call (any callee). -/
def GlobFnStepCallCase : Prop := GlobFnStepAt fun i _ => ∃ c, i = some (.call c)

/-- Arm: an `alloca`. -/
def GlobFnStepAllocaCase : Prop :=
  GlobFnStepAt fun i _ => ∃ t cw n al sd, i = some (.alloca t cw n al sd)

/-- Arm: a store. -/
def GlobFnStepStoreCase : Prop :=
  GlobFnStepAt fun i _ => ∃ t v p al vol atm sp, i = some (.store t v p al vol atm sp)

/-- Arm: a load. -/
def GlobFnStepLoadCase : Prop :=
  GlobFnStepAt fun i _ => ∃ t p al vol md atm sp, i = some (.load t p al vol md atm sp)

/-- Arm: any other instruction (no call, `alloca`, load or store). -/
def GlobFnStepOpCase : Prop :=
  GlobFnStepAt fun i _ => ∃ i', i = some i' ∧ (∀ c, i' ≠ .call c) ∧
    (∀ t cw n al sd, i' ≠ .alloca t cw n al sd) ∧
    (∀ t p al vol md atm sp, i' ≠ .load t p al vol md atm sp) ∧
    (∀ t v p al vol atm sp, i' ≠ .store t v p al vol atm sp)

/-- Arm: no instruction left, and the terminator jumps (`br`, `condBr`, `switch`) or is
`unreachable`. -/
def GlobFnStepJumpCase : Prop :=
  GlobFnStepAt fun i t => i = none ∧
    ((∃ j, t = .br j) ∨ (∃ c j1 j2, t = .condBr c j1 j2) ∨ (∃ w c jd cs, t = .switch w c jd cs) ∨
      t = .unreachable)

/-- Arm: no instruction left, and the terminator is `ret`. -/
def GlobFnStepRetCase : Prop := GlobFnStepAt fun i t => i = none ∧ ∃ v, t = .ret v

/-! ## `GlobFnStepCase` from its arms -/

/-- **`GlobFnStepCase` from the seven arms**: the frame's function and block are the ones `fnStep`
fetches (`func?_run`, `block?_run`); its current instruction is a call, an `alloca`, a store, a
load, another instruction, or absent. When it is absent, the terminator is a jump, `unreachable` or
`ret`: F4's `termL4` excludes `invoke`, `resume` and `indirectbr`. -/
theorem globFnStepCase_of (hC : GlobFnStepCallCase) (hAl : GlobFnStepAllocaCase)
    (hS : GlobFnStepStoreCase) (hL : GlobFnStepLoadCase) (hO : GlobFnStepOpCase)
    (hJ : GlobFnStepJumpCase) (hR : GlobFnStepRetCase) : GlobFnStepCase := by
  intro m f args o hset fr st s hx hW l y s' hrun
  letI : Who := Who.main
  have hrun0 := hrun
  unfold fnStep at hrun
  obtain ⟨_, fn, s1, _, h1, hr1⟩ := run_bind_ok_inv hrun
  obtain ⟨hfe, -⟩ := UBFreeOracleIndepAFnStep.func?_run h1
  obtain ⟨_, b, s2, _, h2, -⟩ := run_bind_ok_inv hr1
  obtain ⟨hb, -⟩ := UBFreeOracleIndepAFnStep.block?_run h2
  have hP : ∀ {P : Option Inst → Term → Prop}, P b.insts[fr.pc]? b.term →
      ∀ fn' b', m.funcs[fr.fn]? = some fn' → fn'.blocks[fr.blk]? = some b' →
        P b'.insts[fr.pc]? b'.term := by
    intro P h fn' b' h1' h2'
    rw [hfe] at h1'; cases h1'; rw [hb] at h2'; cases h2'; exact h
  have hgen : ∀ i' : Inst, b.insts[fr.pc]? = some i' → (∀ c, i' ≠ .call c) →
      (∀ t cw n al sd, i' ≠ .alloca t cw n al sd) →
      (∀ t p al vol md atm sp, i' ≠ .load t p al vol md atm sp) →
      (∀ t v p al vol atm sp, i' ≠ .store t v p al vol atm sp) → MemGlobKeep s.mem s'.mem :=
    fun i' hi h1 h2 h3 h4 =>
      hO m f args o hset fr st s hx hW (hP (P := fun i _ => ∃ i', i = some i' ∧ (∀ c, i' ≠ .call c) ∧
        (∀ t cw n al sd, i' ≠ .alloca t cw n al sd) ∧
        (∀ t p al vol md atm sp, i' ≠ .load t p al vol md atm sp) ∧
        (∀ t v p al vol atm sp, i' ≠ .store t v p al vol atm sp)) ⟨i', hi, h1, h2, h3, h4⟩) l y s' hrun0
  cases hi : b.insts[fr.pc]? with
  | none =>
    have hm := UBFreeOracleIndepAReachInit.inF4L_of_setting hset
    have hterm := (UBFreeOracleIndepAFnStep.blockL4_of hm (Array.mem_of_getElem? hfe)
      (Array.mem_of_getElem? hb)).2
    have hJ' := fun (h : (∃ j, b.term = .br j) ∨ (∃ c j1 j2, b.term = .condBr c j1 j2) ∨
        (∃ w c jd cs, b.term = .switch w c jd cs) ∨ b.term = .unreachable) =>
      hJ m f args o hset fr st s hx hW (hP (P := fun i t => i = none ∧
        ((∃ j, t = .br j) ∨ (∃ c j1 j2, t = .condBr c j1 j2) ∨ (∃ w c jd cs, t = .switch w c jd cs) ∨
          t = .unreachable)) ⟨hi, h⟩) l y s' hrun0
    cases ht : b.term with
    | br j => exact hJ' (.inl ⟨j, ht⟩)
    | condBr c j1 j2 => exact hJ' (.inr (.inl ⟨c, j1, j2, ht⟩))
    | switch w c jd cs => exact hJ' (.inr (.inr (.inl ⟨w, c, jd, cs, ht⟩)))
    | unreachable => exact hJ' (.inr (.inr (.inr ht)))
    | ret v =>
      exact hR m f args o hset fr st s hx hW
        (hP (P := fun i t => i = none ∧ ∃ v, t = .ret v) ⟨hi, v, ht⟩) l y s' hrun0
    | invoke c j1 j2 => rw [ht] at hterm; simp [Equiv.Corr.termL4] at hterm
    | resume e => rw [ht] at hterm; simp [Equiv.Corr.termL4] at hterm
    | indirectbr a ts => rw [ht] at hterm; simp [Equiv.Corr.termL4] at hterm
  | some i =>
    cases i with
    | call c => exact hC m f args o hset fr st s hx hW (hP (P := fun i _ => ∃ c, i = some (.call c)) ⟨c, hi⟩) l y s' hrun0
    | alloca t cw n al sd =>
      exact hAl m f args o hset fr st s hx hW (hP (P := fun i _ => ∃ t cw n al sd, i = some (.alloca t cw n al sd))
        ⟨t, cw, n, al, sd, hi⟩) l y s' hrun0
    | load t p al vol md atm sp =>
      exact hL m f args o hset fr st s hx hW (hP (P := fun i _ => ∃ t p al vol md atm sp, i = some (.load t p al vol md atm sp))
        ⟨t, p, al, vol, md, atm, sp, hi⟩) l y s' hrun0
    | store t v p al vol atm sp =>
      exact hS m f args o hset fr st s hx hW (hP (P := fun i _ => ∃ t v p al vol atm sp, i = some (.store t v p al vol atm sp))
        ⟨t, v, p, al, vol, atm, sp, hi⟩) l y s' hrun0
    | _ =>
      exact hgen _ hi (fun _ h => by cases h) (fun _ _ _ _ _ h => by cases h)
        (fun _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ h => by cases h)

/-- **`GlobMemStep` from the seven `fnStep` arms**, through `UBFreeOracleIndepAAuxGlobFnStep`'s
`globMemStep_of_fnStep`. -/
theorem globMemStep_of_arms (hC : GlobFnStepCallCase) (hAl : GlobFnStepAllocaCase)
    (hS : GlobFnStepStoreCase) (hL : GlobFnStepLoadCase) (hO : GlobFnStepOpCase)
    (hJ : GlobFnStepJumpCase) (hR : GlobFnStepRetCase) : GlobMemStep :=
  globMemStep_of_fnStep (globFnStepCase_of hC hAl hS hL hO hJ hR)

end Equiv.Whole.UBFreeOracleIndepAAux
