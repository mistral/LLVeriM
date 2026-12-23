import Equiv.Whole.ArgvStrChainTerm
import Equiv.Whole.WildPairsF6JumpReached

/-!
# Rule 6 for argc-drop C, case 3

Case 3's L side is a machine step `machineT {} m o (.exec (.fn fr) st, s) = .ret l (.inl x')` at a
function frame past its block's instructions. `ArgvStrChainTerm.termB_of_machineT` reads it as the
terminator's block run, either jumping to `(lb', ρ')` with `x'` at `jumpFr fr.fn lb' ρ'`, or returning
`r` with `x'` at `.ret r st`. Here that bridge is applied to real configurations of g8_phi.ll
(`WildPairsF6JumpReached.g8_phiM`, the module of the Vellvm-side reached jump `gp_jump_reach`):
LLVM2Lean's run from `@main`'s call (`initModule`, then the call) at the zero oracle `o0`. Every run
fact is kernel evaluation (`termStepB`).

**Instances**
* `g8_jump`: after 4 machine steps, the frame is at block 0's `br label %next`. The bridge's jump arm
  holds with successor label 1, and the next configuration is `jumpFr fr.fn 1 ρ'` above the same frames.
* `g8_ret`: after 8 machine steps, the frame is at block 3's `ret i32 9`. The bridge's return arm holds,
  and the next configuration is `.ret r st`.

**Mutations**
* `g8_jump_wrong_label` (the successor label is the machine's): at `g8_jump`'s configuration, a block
  entry at any label other than 1 is not the machine's next configuration.
* `g8_arms_exclusive` (the arm is the machine's): at `g8_jump`'s configuration the terminator's block
  run returns nothing, and at `g8_ret`'s it jumps nowhere.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrChainTermExamples

open Equiv.Whole.ArgvStrEq

/-- The zero oracle. -/
def o0 : Orc := ⟨fun _ => 0, fun _ => 0⟩

/-- LLVM2Lean's set-up of a function `f` with no arguments: `initModule`, then the call. -/
def setupOf (m : Module) (f : FnId) : M CallTarget := letI : Who := Who.main; do
  initModule m
  return { code := .fn f, args := [] }

/-- g8_phi.ll's LLVM2Lean module. -/
abbrev gM : Module := Equiv.Whole.WildPairsF6JumpReached.g8_phiM

/-- After `n` machine steps from `@main`'s call, the frame is past its block's instructions at an F6
terminator, and the machine's next step continues (`.inl`) at a function frame at label `lb`
(`some lb`), or at a frame's return (`none`). -/
def termStepB (m : Module) (n : Nat) (lb : Option Label) : Bool :=
  match Exec.run {} m (setupOf m 0) o0 (fun _ _ _ => ()) n () with
  | (.outOfFuel _ (.exec (.fn fr) st, s), _) =>
    match m.funcs[fr.fn]? with
    | some fn => match fn.blocks[fr.blk]? with
      | some b => b.insts[fr.pc]?.isNone && SimpleTerm b.term &&
          (match machineT {} m o0 (.exec (.fn fr) st, s), lb with
          | T.ret _ (.inl (MState.exec (.fn fr') _, _)), some lb => fr'.blk == lb
          | T.ret _ (.inl (MState.ret _ _, _)), none => true
          | _, _ => false)
      | none => false
    | none => false
  | _ => false

theorem of_termStepB {m : Module} {n : Nat} {lb : Option Label} (h : termStepB m n lb = true) :
    ∃ evs fr st s fn b l x',
      Exec.run {} m (setupOf m 0) o0 (fun _ _ _ => ()) n () = (.outOfFuel evs (.exec (.fn fr) st, s), ()) ∧
      m.funcs[fr.fn]? = some fn ∧ fn.blocks[fr.blk]? = some b ∧ b.insts[fr.pc]? = none ∧
      SimpleTerm b.term = true ∧ machineT {} m o0 (.exec (.fn fr) st, s) = .ret l (.inl x') ∧
      (match lb with
       | some lb => ∃ fr' st', x'.1 = .exec (.fn fr') st' ∧ fr'.blk = lb
       | none => ∃ r st', x'.1 = .ret r st') := by
  unfold termStepB at h
  split at h
  · rename_i evs fr st s u hr
    split at h <;> try cases h
    rename_i fn hf
    split at h <;> try cases h
    rename_i b hb
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
    obtain ⟨⟨hpc, hT⟩, h⟩ := h
    generalize hM : machineT {} m o0 (.exec (.fn fr) st, s) = R at h
    refine ⟨evs, fr, st, s, fn, b, ?_⟩
    rcases R with ⟨l, (⟨y, s'⟩ | e)⟩ | dv
    · refine ⟨l, (y, s'), by cases u; exact hr, hf, hb, hpc, hT, hM, ?_⟩
      cases lb with
      | some lb =>
        rcases y with c | ⟨fr' | fr', st'⟩ | ⟨r, st'⟩ <;> simp at h
        exact ⟨fr', st', rfl, h⟩
      | none =>
        rcases y with c | ⟨fr' | fr', st'⟩ | ⟨r, st'⟩ <;> simp at h
        exact ⟨r, st', rfl⟩
    · cases lb <;> simp at h
    · cases lb <;> simp at h
  · cases h

theorem g8_jumpB : termStepB gM 4 (some 1) = true := by decide +kernel
theorem g8_retB : termStepB gM 8 none = true := by decide +kernel

/-- The module's meaning of calls, LLVM2Lean's `Module.call` at `Who.main`. -/
def callM : CallTarget → M Ret := letI : Who := Who.main; Module.call {} gM

/-! ## Instance: a reached jump -/

/-- **Instance, jump** (`termB_of_machineT` on g8_phi.ll): after 4 machine steps from `@main`'s call,
the frame is at block 0's terminator `br label %next`. The machine's next step is the terminator's
block run (at the module's calls) jumping to label 1 with registers `ρ'`, and the next configuration
is the successor's entry `jumpFr fr.fn 1 ρ'` above the same frames. -/
theorem g8_jump : ∃ evs fr st s fn b l x' ρ',
    Exec.run {} gM (setupOf gM 0) o0 (fun _ _ _ => ()) 4 () = (.outOfFuel evs (.exec (.fn fr) st, s), ()) ∧
    gM.funcs[fr.fn]? = some fn ∧ fn.blocks[fr.blk]? = some b ∧ b.insts[fr.pc]? = none ∧
    machineT {} gM o0 (.exec (.fn fr) st, s) = .ret l (.inl x') ∧
    (haveI : Who := Who.main; blockStep (termB {} gM callM fr.fn fn fr.env b.term)).run o0 s =
      .ret l (.ok (.inl (1, ρ')), x'.2) ∧
    x'.1 = .exec (.fn (jumpFr fr.fn 1 ρ')) st := by
  obtain ⟨evs, fr, st, s, fn, b, l, x', hr, hf, hb, hpc, hT, hM, fr', st', hx, hlb⟩ := of_termStepB g8_jumpB
  rcases termB_of_machineT callM hf hb hpc hT hM with ⟨lb', ρ', hB, hx'⟩ | ⟨r, _, hx'⟩
  · have hx2 := hx'
    rw [hx] at hx2
    simp only [MState.exec.injEq, CallFrame.fn.injEq] at hx2
    obtain ⟨rfl, -⟩ := hx2
    subst hlb
    exact ⟨evs, fr, st, s, fn, b, l, x', ρ', hr, hf, hb, hpc, hM, hB, hx'⟩
  · rw [hx] at hx'; cases hx'

/-! ## Instance: a reached return -/

/-- **Instance, return** (`termB_of_machineT` on g8_phi.ll): after 8 machine steps, the frame is at
block 3's terminator `ret i32 9`. The machine's next step is the terminator's block run returning `r`,
and the next configuration is the popped frame `.ret r st`. -/
theorem g8_ret : ∃ evs fr st s fn b l x' r,
    Exec.run {} gM (setupOf gM 0) o0 (fun _ _ _ => ()) 8 () = (.outOfFuel evs (.exec (.fn fr) st, s), ()) ∧
    gM.funcs[fr.fn]? = some fn ∧ fn.blocks[fr.blk]? = some b ∧ b.insts[fr.pc]? = none ∧
    machineT {} gM o0 (.exec (.fn fr) st, s) = .ret l (.inl x') ∧
    (haveI : Who := Who.main; blockStep (termB {} gM callM fr.fn fn fr.env b.term)).run o0 s =
      .ret l (.ok (.inr r), x'.2) ∧
    x'.1 = .ret r st := by
  obtain ⟨evs, fr, st, s, fn, b, l, x', hr, hf, hb, hpc, hT, hM, r', st', hx⟩ := of_termStepB g8_retB
  rcases termB_of_machineT callM hf hb hpc hT hM with ⟨lb', ρ', _, hx'⟩ | ⟨r, hB, hx'⟩
  · rw [hx] at hx'; cases hx'
  · exact ⟨evs, fr, st, s, fn, b, l, x', r, hr, hf, hb, hpc, hM, hB, hx'⟩

/-! ## Mutations -/

/-- **Mutation, the successor label** (the `lb'` is the machine's): at `g8_jump`'s configuration, a
block entry at any label other than 1 is not the machine's next configuration, whatever its
registers and state. -/
theorem g8_jump_wrong_label : ∃ evs fr st s,
    Exec.run {} gM (setupOf gM 0) o0 (fun _ _ _ => ()) 4 () = (.outOfFuel evs (.exec (.fn fr) st, s), ()) ∧
    ∀ (lb : Label) (ρ : Env) (l : List Event) (s' : St), lb ≠ 1 →
      machineT {} gM o0 (.exec (.fn fr) st, s) ≠ .ret l (.inl (.exec (.fn (jumpFr fr.fn lb ρ)) st, s')) := by
  obtain ⟨evs, fr, st, s, fn, b, l, x', hr, hf, hb, hpc, hT, hM, fr', st', hx, hlb⟩ := of_termStepB g8_jumpB
  refine ⟨evs, fr, st, s, hr, fun lb ρ l' s' hne he => hne ?_⟩
  rw [hM] at he
  simp only [T.ret.injEq, Sum.inl.injEq] at he
  obtain ⟨-, rfl⟩ := he
  simp only [MState.exec.injEq, CallFrame.fn.injEq] at hx
  rw [← hlb, ← hx.1]

/-- **Mutation, the arm** (the jump/return split is the machine's): at `g8_jump`'s configuration the
terminator's block run returns nothing, and at `g8_ret`'s it jumps nowhere. -/
theorem g8_arms_exclusive :
    (∃ evs fr st s fn b,
      Exec.run {} gM (setupOf gM 0) o0 (fun _ _ _ => ()) 4 () = (.outOfFuel evs (.exec (.fn fr) st, s), ()) ∧
      gM.funcs[fr.fn]? = some fn ∧ fn.blocks[fr.blk]? = some b ∧
      ∀ (r : Ret) (l : List Event) (s' : St),
        (haveI : Who := Who.main; blockStep (termB {} gM callM fr.fn fn fr.env b.term)).run o0 s ≠
          .ret l (.ok (.inr r), s')) ∧
    (∃ evs fr st s fn b,
      Exec.run {} gM (setupOf gM 0) o0 (fun _ _ _ => ()) 8 () = (.outOfFuel evs (.exec (.fn fr) st, s), ()) ∧
      gM.funcs[fr.fn]? = some fn ∧ fn.blocks[fr.blk]? = some b ∧
      ∀ (lb : Label) (ρ : Env) (l : List Event) (s' : St),
        (haveI : Who := Who.main; blockStep (termB {} gM callM fr.fn fn fr.env b.term)).run o0 s ≠
          .ret l (.ok (.inl (lb, ρ)), s')) := by
  constructor
  · obtain ⟨evs, fr, st, s, fn, b, l, x', ρ', hr, hf, hb, -, -, hB, -⟩ := g8_jump
    refine ⟨evs, fr, st, s, fn, b, hr, hf, hb, fun r l' s' he => ?_⟩
    rw [hB] at he; simp at he
  · obtain ⟨evs, fr, st, s, fn, b, l, x', r, hr, hf, hb, -, -, hB, -⟩ := g8_ret
    refine ⟨evs, fr, st, s, fn, b, hr, hf, hb, fun lb ρ l' s' he => ?_⟩
    rw [hB] at he; simp at he

end Equiv.Whole.ArgvStrChainTermExamples
