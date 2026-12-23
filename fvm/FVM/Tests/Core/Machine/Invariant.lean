import FVM.Core.Machine.Invariant
import FVM.Core.Logic.Admissible
import FVM.Tests.Core.Machine.Toy

/-!
# Tests for `FVM.Core.Machine.Invariant`

The toy language's analogue of checker soundness: a static checker `progWf` (every function has
an entry block, every call names a function, every jump names a block of its function), and the
dynamic theorem that a call of a checked program never aborts (`no_abort`), over the monad
`ReaderT Nat (ExceptT String (LogBase Nat))` (divergence allowed through its
`PartialWP`). The aborts of the toy language ("no function", "no block") stand for the ill-formed
programs of a language. The proof instantiates
`FrameInv` and is local to each primitive; `callBig` and the machine come for free, from the empty
stack and above any stack of placed frames (`no_abort_stack`). The unchecked program `prog` (whose
`bad` jumps to a missing block) does abort, so the checker hypothesis is not vacuous.
-/

open Lean.Order Std.WP

namespace FVM.Tests.Core.Machine.Invariant

open FVM FVM.Tests.Core.Machine.Toy

/-! ## The toy checker -/

def instrWf (n : Nat) : Instr → Bool
  | .call _ f _ => decide (f < n)
  | _ => true

def termWf (nb : Nat) : Term → Bool
  | .br l => decide (l < nb)
  | .brz _ t e => decide (t < nb) && decide (e < nb)
  | .ret _ => true

def funcWf (n : Nat) (fn : Func) : Bool :=
  decide (0 < fn.blocks.length) &&
    fn.blocks.all fun b => b.insts.all (instrWf n) && termWf fn.blocks.length b.term

/-- The toy checker. -/
def progWf (p : Prog) : Bool := p.all (funcWf p.length)

/-- A frame is placed: its function exists and its block is one of the function's. -/
def Placed (p : Prog) (fr : Frame) : Prop :=
  ∃ fn, p[fr.fn]? = some fn ∧ fr.blk < fn.blocks.length

/-- Assertions over `LM`: the reader value and the event log. -/
abbrev Assn := Nat → List Nat → Prop

/-- Exception postconditions of `LM`: per abort message, and on divergence. -/
abbrev EP := (String → List Nat → Prop) × (Unit → Prop)

/-- No abort; divergence allowed (partial correctness). -/
def noAbort : EP := ((fun _ _ => False), fun _ => True)

/-! ## The invariant, primitive by primitive -/

section
variable {p : Prog} (hp : progWf p = true)

include hp in
theorem func_wf {f : Nat} {fn : Func} (h : p[f]? = some fn) : funcWf p.length fn = true := by
  have := List.all_eq_true.mp hp fn (List.mem_of_getElem? h)
  exact this

include hp in
theorem block_wf {f : Nat} {fn : Func} (h : p[f]? = some fn) {l : Nat} {b : Block}
    (hb : fn.blocks[l]? = some b) :
    b.insts.all (instrWf p.length) = true ∧ termWf fn.blocks.length b.term = true := by
  have h1 := func_wf hp h
  simp only [funcWf, Bool.and_eq_true, List.all_eq_true] at h1
  have := h1.2 b (List.mem_of_getElem? hb)
  simpa using this

/-- A pure precondition: it suffices to prove the triple from `⊤` assuming it. -/
theorem triple_pure_pre {α : Type} {φ : Prop} {x : LM α} {Q : α → Assn}
    {E : EP} (h : φ → Triple x (fun _ _ => True) Q E) : Triple x (fun _ _ => φ) Q E :=
  ⟨fun r hh hφ => (h hφ).le_wp r hh trivial⟩

include hp in
theorem init_inv (c : Call) :
    Triple (init p c : LM Frame) (fun _ _ => c.1 < p.length)
      (fun fr _ _ => Placed p fr) noAbort := by
  refine triple_pure_pre fun hc => ?_
  have hget : p[c.1]? = some p[c.1] := List.getElem?_eq_getElem hc
  have hwf := func_wf hp hget
  simp only [funcWf, Bool.and_eq_true, decide_eq_true_eq] at hwf
  simp only [init, hget]
  exact Triple.pure _ fun _ _ _ => ⟨_, hget, hwf.1⟩

include hp in
theorem fstep_inv (fr : Frame) :
    Triple (fstep p fr : LM _) (fun _ _ => Placed p fr)
      (stepPost (fun fr _ _ => Placed p fr) (fun _ _ _ => True)
        (fun s c' => ⌜Placed p s⌝ ⊓ fun _ _ => c'.1 < p.length)) noAbort := by
  refine triple_pure_pre fun ⟨fn, hfn, hblk⟩ => ?_
  have hb : fn.blocks[fr.blk]? = some fn.blocks[fr.blk] := List.getElem?_eq_getElem hblk
  have hblock : p.block fr.fn fr.blk = some fn.blocks[fr.blk] := by
    simp [Prog.block, hfn, hb]
  obtain ⟨hins, hterm⟩ := block_wf hp hfn hb
  simp only [fstep, hblock]
  cases hi : fn.blocks[fr.blk].insts[fr.pc]? with
  | some i =>
    have hiwf : instrWf p.length i = true :=
      List.all_eq_true.mp hins i (List.mem_of_getElem? hi)
    cases i with
    | op d e => exact Triple.pure _ fun _ _ _ => ⟨fn, hfn, hblk⟩
    | tick r =>
      exact Triple.bind _ _ (fun _ _ _ => True)
        ⟨fun _ _ _ => by rw [wp_stack_eq]; trivial⟩ fun _ => Triple.pure _ fun _ _ _ => ⟨fn, hfn, hblk⟩
    | call d f as =>
      simp only [instrWf, decide_eq_true_eq] at hiwf
      refine Triple.pure _ fun o h _ => ?_
      show (⌜Placed p (fr.suspend d)⌝ ⊓ fun _ _ => f < p.length) o h
      simp only [meet_apply, meet_prop_eq_and, CompleteLattice.ofProp_apply, ofProp_prop_eq]
      exact ⟨⟨fn, hfn, hblk⟩, hiwf⟩
  | none =>
    refine Triple.pure _ fun _ _ _ => ?_
    cases ht : fn.blocks[fr.blk].term with
    | br l =>
      simp only [ht, termWf, decide_eq_true_eq] at hterm
      exact ⟨fn, hfn, hterm⟩
    | brz r t e =>
      simp only [ht, termWf, Bool.and_eq_true, decide_eq_true_eq] at hterm
      refine ⟨fn, hfn, ?_⟩
      show (if fr.regs r = 0 then t else e) < _
      split <;> simp [hterm]
    | ret r => trivial

/-- The toy language's frame invariant under `noAbort`. -/
def inv : FrameInv (fun P E => ∀ r s, P r s → E.2 ()) Unit
    (sem p : FrameSem LM Call Frame Nat) noAbort where
  pre _ c _ _ := c.1 < p.length
  post _ _ _ _ _ := True
  frame _ _ fr _ _ := Placed p fr
  susp _ _ fr _ := Placed p fr
  callee _ _ _ _ := ()
  init _ c := init_inv hp c
  fstep _ _ fr := fstep_inv hp fr
  resume _ _ _ _ _ hs := Triple.pure _ fun _ _ _ => hs
  divPre _ _ _ _ _ := trivial
  divFrame _ _ _ _ _ _ := trivial

include hp in
/-- **No abort** (the toy's checker soundness): a call of a function of a checked program never
aborts on the big step; `no_abort_machine` gives the same on the machine. -/
theorem no_abort (c : Call) :
    Triple (callBig (sem p : FrameSem LM Call Frame Nat) c) (fun _ _ => c.1 < p.length)
      (fun _ _ _ => True) noAbort :=
  (inv hp).callBig () c

include hp in
theorem no_abort_machine (c : Call) :
    Triple (runM (sem p : FrameSem LM Call Frame Nat) (.call c [])) (fun _ _ => c.1 < p.length)
      (fun _ _ _ => True) noAbort :=
  (inv hp).runM_call_nil () c

include hp in
/-- **No abort above a stack** (`FrameInv.runM_call`, `FrameInv.contBig`): a call run by the
machine above any stack of placed suspended frames never aborts; each suspended frame is resumed
and its activation finished under the frame invariant. -/
theorem no_abort_stack (c : Call) : ∀ st : List Frame, (∀ s ∈ st, Placed p s) →
    Triple (runM (sem p : FrameSem LM Call Frame Nat) (.call c st)) (fun _ _ => c.1 < p.length)
      (fun _ _ _ => True) noAbort := by
  intro st hst
  refine (inv hp).runM_call () c st fun r => ?_
  induction st generalizing r with
  | nil => exact Triple.pure _ fun _ _ _ => trivial
  | cons s st ih =>
    rw [resumeBig_cons]
    refine Triple.bind _ _ (fun _ _ _ => True) ?_
      fun r' => ih (fun s' h => hst s' (List.mem_cons_of_mem _ h)) r'
    exact (inv hp).contBig (fun fr _ _ => Placed p fr) (fun _ _ _ => True)
      (fun fr _ => Placed p fr) (fun _ _ => ()) ((inv hp).divFrame () c) ((inv hp).fstep () c)
      ((inv hp).resume () c) ((inv hp).resume () c s c r (hst s (List.mem_cons_self ..)))

end

/-! ## On concrete programs -/

/-- The toy programs before `bad` (without `bad` and `twice`). -/
def good : Prog := [fact, fib, sumLoop, main, spin]

theorem good_wf : progWf good = true := by decide

example (n : Nat) : Triple (callBig (sem good : FrameSem LM Call Frame Nat) (3, [n]))
    (fun _ _ => True) (fun _ _ _ => True) noAbort :=
  ⟨fun o hh _ => (no_abort good_wf (3, [n])).le_wp o hh (show 3 < good.length by decide)⟩

/-- The checker rejects `prog` (its `bad` jumps to a missing block)... -/
example : progWf prog = false := by decide

-- ...and indeed `bad` aborts: the hypothesis of `no_abort` is not vacuous.
#guard obsLM (callBig (sem prog) (5, [])) == some ([], .inl "no block")

end FVM.Tests.Core.Machine.Invariant
