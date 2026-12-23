import FVM.Core.Machine.Compress
import FVM.Tests.Core.Machine.Toy

/-!
# Tests for `FVM.Core.Machine.Compress`

The compression equation of the toy language: its direct-style block step (the rest of a block
with calls inline, then the terminator) is its per-instruction frame step, compressed past
mid-block frames (`pc ≠ 0`).
The proof is one case per instruction kind through `comp_eq_of_step`, with rank "the instructions
left in the block" (docs: machine layer, "Three rules for a frame semantics", rule 3).
Consequences: the big step and the machine are the block-level loop, checked by evaluation, and a
contract proved by fixpoint induction at block granularity.
-/

open Lean.Order

namespace FVM.Tests.Core.Machine.Compress

open FVM FVM.Tests.Core.Machine.Toy

section Block
variable {m : Type → Type} [Monad m] [ToyEff m]

/-- The rest of a block from a frame, direct style: instructions in order, calls through `call`,
then the terminator. -/
def runInsts (call : Call → m Nat) (b : Block) : Frame → List Instr → m (Frame ⊕ Nat)
  | fr, [] => pure (b.term.step fr)
  | fr, .op d e :: is => runInsts call b (fr.set d (e.eval fr.regs)).next is
  | fr, .tick r :: is => do ToyEff.tick (fr.regs r); runInsts call b fr.next is
  | fr, .call d f as :: is => do
      let v ← call (f, as.map fr.regs)
      runInsts call b ((fr.suspend d).resume v) is

/-- The block step: one loop state per block entry, calls inline. -/
def blockStep (p : Prog) (call : Call → m Nat) (fr : Frame) : m (Frame ⊕ Nat) :=
  match p.block fr.fn fr.blk with
  | none => ToyEff.fail "no block"
  | some b => runInsts call b fr (b.insts.drop fr.pc)

/-- Mid-block frames: not cut points. -/
def Mid (fr : Frame) : Bool := fr.pc != 0

/-- The instructions left in the frame's block. -/
def rank (p : Prog) (fr : Frame) : Nat :=
  match p.block fr.fn fr.blk with
  | none => 0
  | some b => b.insts.length - fr.pc

omit [ToyEff m] in
/-- A terminator's successor is a block entry (`pc = 0`) or a result: it stops compression. -/
theorem term_step_stops [LawfulMonad m] (fr : Frame) (t : Term) (K : Frame → m (Frame ⊕ Nat)) :
    (pure (t.step fr) >>= compK Mid K : m (Frame ⊕ Nat)) = pure (t.step fr) := by
  cases t <;> simp [Term.step, Frame.enter, Mid]

/-- The frame step's continuation after a terminator. -/
theorem bigK_term (p : Prog) (call : Call → m Nat) (x : Frame ⊕ Nat) :
    bigK (sem p) call (Sum.map id Sum.inl x) = pure x := by
  cases x <;> rfl

/-- **The compression equation of the toy language**: its frame step, compressed past mid-block
frames, is its block step, for every meaning of calls. -/
theorem comp_eq_blockStep [LawfulMonad m] [∀ α, CCPO (m α)] [MonoBind m] (p : Prog)
    (call : Call → m Nat) : comp Mid (bigStep (sem p) call) = blockStep p call := by
  refine comp_eq_of_step Mid _ _ (rank p) fun fr K hK => ?_
  unfold bigStep blockStep
  simp only [sem_fstep, fstep]
  cases hb : p.block fr.fn fr.blk with
  | none => simp [ToyEff.fail_bind]
  | some b =>
    dsimp only
    -- a successor `fr'` in the same block, one instruction further, is resumed by `blockStep`
    have next : ∀ fr' : Frame, fr'.fn = fr.fn → fr'.blk = fr.blk → fr'.pc = fr.pc + 1 →
        fr.pc < b.insts.length → K fr' = runInsts call b fr' (b.insts.drop fr'.pc) := by
      intro fr' hfn hblk hpc hlt
      rw [hK fr' (by simp [Mid, hpc]) (by simp only [rank, hfn, hblk, hb]; omega), blockStep,
        hfn, hblk, hb]
    cases hi : b.insts[fr.pc]? with
    | none =>
      have hd : b.insts.drop fr.pc = [] := by
        rw [List.drop_eq_nil_iff]; exact List.getElem?_eq_none_iff.mp hi
      rw [hd, runInsts]; dsimp only
      rw [pure_bind, bigK_term]
      exact term_step_stops fr b.term K
    | some i =>
      have hlt : fr.pc < b.insts.length := (List.getElem?_eq_some_iff.mp hi).1
      have hd : b.insts.drop fr.pc = i :: b.insts.drop (fr.pc + 1) := by
        rw [← List.getElem_cons_drop hlt]; simp [(List.getElem?_eq_some_iff.mp hi).2]
      rw [hd]
      cases i with
      | op d e =>
        simp only [Instr.step, pure_bind, bigK_inl, runInsts]
        rw [compK_inl_true _ (by simp [Mid, Frame.next])]
        exact next _ rfl rfl rfl hlt
      | tick r =>
        simp only [Instr.step, bind_assoc, pure_bind, bigK_inl, runInsts]
        congr 1; funext u
        rw [compK_inl_true _ (by simp [Mid, Frame.next])]
        exact next _ rfl rfl rfl hlt
      | call d f as =>
        simp only [Instr.step, bind_assoc, pure_bind, bigK_call, sem_resume, runInsts]
        congr 1; funext v
        rw [compK_inl_true _ (by simp [Mid, Frame.resume, Frame.set, Frame.suspend, Frame.next])]
        exact next _ rfl rfl rfl hlt

/-! ### `fact`'s blocks, in any monad -/

/-- The entry block: branch on `n = 0`. -/
theorem fact_b0 [LawfulMonad m] (X : Call → m Nat) (n : Nat) :
    blockStep prog X ⟨0, 0, 0, initRegs [n], 0⟩ =
      pure (.inl ⟨0, if n = 0 then 1 else 2, 0, initRegs [n], 0⟩) := by
  simp [blockStep, Prog.block, prog, fact, runInsts, Term.step, Frame.enter, initRegs]

/-- The base case block: return 1. -/
theorem fact_b1 [LawfulMonad m] (X : Call → m Nat) :
    blockStep prog X ⟨0, 1, 0, initRegs [0], 0⟩ = pure (.inr 1) := by
  simp [blockStep, Prog.block, prog, fact, runInsts, Term.step, Frame.set, Frame.next, Regs.set,
    Expr.eval]

/-- The recursive block: one call (inline, through `X`), a tick of its result, and return
`(k + 1) * fact k`. -/
theorem fact_b2 [LawfulMonad m] (X : Call → m Nat) (k : Nat) :
    blockStep prog X ⟨0, 2, 0, initRegs [k + 1], 0⟩ =
      (X (0, [k]) >>= fun w => ToyEff.tick w >>= fun _ => pure (.inr ((k + 1) * w))) := by
  simp [blockStep, Prog.block, prog, fact, runInsts, Term.step, Frame.set, Frame.next, Regs.set,
    Expr.eval, Frame.suspend, Frame.resume, initRegs]

/-- `fact`'s activation, at block granularity, for any meaning `X` of calls: block 0, then block 1
or block 2, then return. -/
theorem fact_body [LawfulMonad m] [∀ α, CCPO (m α)] [MonoBind m] (X : Call → m Nat) (n : Nat) :
    (init prog (0, [n]) >>= iter (blockStep prog X)) =
      match n with
      | 0 => pure 1
      | k + 1 => X (0, [k]) >>= fun w => ToyEff.tick w >>= fun _ => pure ((k + 1) * w) := by
  show (pure ⟨0, 0, 0, initRegs [n], 0⟩ >>= iter (blockStep prog X)) = _
  rw [pure_bind, iter_unfold, fact_b0, pure_bind, kont_inl]
  cases n with
  | zero => simp only [↓reduceIte]; rw [iter_unfold, fact_b1, pure_bind, kont_inr]
  | succ k =>
    simp only [Nat.add_one_ne_zero, ↓reduceIte]; rw [iter_unfold, fact_b2]
    simp

end Block

/-! ## Rule 3 as `Decreasing`, on a countdown

A countdown `n → n - 1` with cut point `0`: its states have rank `n`, every continuation goes to a
smaller one (rule 3 in miniature; docs: machine layer, "Three rules for a frame semantics"), so
the compression is the unique solution of its unfolding equation, here "jump straight to `0`". -/

def countdown : Nat → Option (Nat ⊕ Unit)
  | 0 => pure (.inr ())
  | n + 1 => pure (.inl n)

def toZero : Nat → Option (Nat ⊕ Unit)
  | 0 => pure (.inr ())
  | _ + 1 => pure (.inl 0)

theorem countdown_decreasing : Decreasing (· != 0) id countdown := by
  intro s K K' hK
  cases s with
  | zero => rfl
  | succ n =>
    show (pure (.inl n) >>= compK _ K) = (pure (.inl n) >>= compK _ K')
    rw [pure_bind, pure_bind]
    cases n with
    | zero => rfl
    | succ k =>
      rw [compK_inl_true _ (by simp), compK_inl_true _ (by simp)]
      exact hK _ (by simp) (by simp [id])

theorem comp_countdown : comp (· != 0) countdown = toZero := by
  refine comp_eq_of_decreasing countdown_decreasing toZero fun s => ?_
  cases s with
  | zero => rfl
  | succ n => cases n <;> rfl

#guard (List.range 5).all fun n => (iter (comp (· != 0) countdown) n) == iter countdown n

/-! ## The big step and the machine are the block loop -/

example (call : Call → LM Nat) :
    iter (bigStep (sem prog) call) = iter (blockStep prog call) :=
  iter_bigStep_eq_block _ Mid _ (comp_eq_blockStep prog) call

theorem callBig_eq_block (c : Call) :
    (callBig (sem prog) c : SM Nat) = (init prog c >>= iter (blockStep prog (callBig (sem prog)))) :=
  callBig_block _ Mid _ (comp_eq_blockStep prog) c

example (c : Call) :
    (runM (sem prog) (.call c []) : LM Nat) =
      (init prog c >>= iter (blockStep prog (callBig (sem prog)))) :=
  runM_call_block _ Mid _ (comp_eq_blockStep prog) c

example (fr : Frame) (st : List Frame) :
    (runM (sem prog) (.exec fr st) : Option Nat) =
      (iter (blockStep prog (callBig (sem prog))) fr >>= resumeM (sem prog) st) :=
  runM_exec_block _ Mid _ (comp_eq_blockStep prog) fr st

-- The block loop computes the same values, counters and events.
#guard (List.range 7).all fun n =>
  obsSM (init prog (3, [n]) >>= iter (blockStep prog (callBig (sem prog)))) ==
    obsSM (runM (sem prog) (.call (3, [n]) []))
#guard (List.range 7).all fun n =>
  obsLM (init prog (3, [n]) >>= iter (blockStep prog (callBig (sem prog)))) ==
    obsLM (runM (sem prog) (.call (3, [n]) []))

/-! ## A contract by fixpoint induction at block granularity

`fact` computes the factorial, whenever it returns (partial correctness over `Option`): one
`callBig_induct_block`, the induction hypothesis used at the recursive call, and the block loop
unfolded at block granularity (`fact_body`). -/

def factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factorial n

/-- The contract, as a predicate on a meaning of calls. -/
def FactOK (X : Call → Option Nat) : Prop := ∀ n v, X (0, [n]) = some v → v = factorial n

theorem adm_FactOK : admissible FactOK :=
  admissible_pi _ fun n => admissible_pi _ fun v =>
    adm_at (P := fun o : Option Nat => o = some v → v = factorial n) (0, [n])
      (admissible_flatOrder _ fun h => by cases h)

theorem fact_big : FactOK (callBig (sem prog)) := by
  refine callBig_induct_block _ Mid _ (comp_eq_blockStep prog) FactOK adm_FactOK ?_
  intro X ih n v h
  replace h : (init prog (0, [n]) >>= iter (blockStep prog X)) = some v := h
  rw [fact_body] at h
  cases n with
  | zero => cases h; rfl
  | succ k =>
    dsimp only at h
    cases hX : X (0, [k]) with
    | none => rw [hX] at h; cases h
    | some w => rw [hX] at h; cases h; rw [ih k w hX]; rfl

/-- ... and the machine satisfies it, by `runM_call_nil`. -/
theorem fact_machine (n v : Nat) (h : (runM (sem prog) (.call (0, [n]) []) : Option Nat) = some v) :
    v = factorial n :=
  fact_big n v (by rwa [runM_call_nil] at h)

end FVM.Tests.Core.Machine.Compress
