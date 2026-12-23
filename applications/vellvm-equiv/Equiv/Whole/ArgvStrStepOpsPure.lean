import Equiv.Whole.ArgvStrStepTriv
import Equiv.Whole.ArgvStrStepMem
import Equiv.Whole.ArgvStrStep
import Equiv.Ops.Vector
import Equiv.Ops.Agg
import Equiv.Ops.VectorElt

/-!
# The pure `.ops` steps on two names

The part of `StepStrOn .ops` (`ArgvStrStepKind`, `ArgvStrStepOps`) whose step reads no
memory at all: a function frame at

| instruction / terminator | step (`fnStep`) | here |
|---|---|---|
| `bin` (scalar or lane-wise) | `Val.binOp`, an `Except` lifted (`Equiv.Ops.binOp_MG_all`) | `SS.liftExcept` |
| `select` | `Val.select` (`select_MG_all`) | `SS.liftExcept` |
| `freeze` | one `chooseInt` per scalar leaf (`chooseInts`) | `SS.chooseInts` |
| `extractValue` / `insertValue` | `Agg` (`extractValue_MG` / `insertValue_MG`) | `SS.liftExcept` |
| `extractElement` / `insertElement` / `shuffleVector` | `VectorElt` (`*_MG`) | `SS.liftExcept` |
| `br` / `condBr` / `switch` | `asCond` of the condition, then `takeJump`: `Func.block?` and the jump's arguments | `SS.takeJump` |
| `unreachable` | `ub` | `SS.throw` |

The operands are plain (`opdPlain_of_opdRel`, as in `ArgvStrStepTriv`): locals and constants other
than pointers to named memory, so their values are the same on both sides (`SS.opdEval`). The
jump arguments are the φ arguments of `JumpRel` (`PhiArgsRel`), operands related by `OpdRel` too.

**Not here.** `icmp`, `cast` and `gep` read block records (`ArgvStrStepOps`' module docstring) and
are excluded by `OpsPure`. The `.ops` dispatcher (`stepStrOn_ops_of`,
`ArgvStrStepOps`) imports this file and calls `ss_ops_pure` and `ss_ops_term`.

**Shared lemmas.** `opdPlain_of_opdRel` (with `constPlain_of_constRel`) is `ArgvStrStepTriv`'s.

Rule 6: the instance is F5's `select` (`InstrF5Examples.hISel`: related by `InstRel`, of kind
`.ops` and `OpsPure`); the mutations are `not_opsPure_gep` (a `gep` is `.ops` but not pure) and
`strTermKind_ret_ne` (a `ret` is not `.ops`).

Everything here is proved; nothing is assumed.
-/

open LLVM2Lean FVM LLVM2Lean.IR FVM.SemM

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq

open Equiv.Corr (ConstRel ConstsRel ZeroConst OpdRel InstRel ExpInstRel CodeRel TermRel JumpRel
  PhiArgsRel CasesRel)

/-- **The pure `.ops` instructions**: every `.ops` instruction but `icmp`, `cast` and `gep`, which
read block records. -/
def OpsPure : Inst → Prop
  | .icmp .. | .cast .. | .gep .. => False
  | _ => True

/-! ## Static facts of a related module (`opdPlain_of_opdRel`: `ArgvStrStepTriv`) -/

/-- The φ arguments of a related jump are plain operands. -/
theorem phiArgs_plain {m : Module} {sc src} :
    ∀ {phis} {os : List Opd}, PhiArgsRel m sc src phis os → ∀ a ∈ os, OpdPlain a
  | _, _, .nil => fun _ h => absurd h List.not_mem_nil
  | _, _, .cons _ ho _ hs => fun a ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact opdPlain_of_opdRel ho
    · exact phiArgs_plain hs a ha

theorem jumpArgs_plain {m : Module} {bs w sc src tgt} {j : Jump} (h : JumpRel m bs w sc src tgt j) :
    ∀ a ∈ j.args, OpdPlain a := by
  obtain ⟨-, -, _, -, hP⟩ := h
  exact phiArgs_plain hP

/-- Every jump of a related `switch`'s case list is related. -/
theorem casesRel_jumpP {m : Module} {bs w sc src sz} :
    ∀ {brs} {cs : List (BitVec sz.toNat × Jump)}, CasesRel m bs w sc src sz brs cs →
      ∀ c ∈ cs, ∃ tgt, JumpRel m bs w sc src tgt c.2
  | _, _, .nil => fun _ h => absurd h List.not_mem_nil
  | _, _, .cons hj hs => fun c hc => by
    rcases List.mem_cons.1 hc with rfl | hc
    · exact ⟨_, hj⟩
    · exact casesRel_jumpP hs c hc

/-! ## Kit additions -/

section
variable {sb : BlockId} {o : Orc}

/-- `chooseInts n`: `n` internal choices, the same on both sides. -/
theorem SS.chooseInts {P : St → Prop} : ∀ n : Nat,
    SS sb o P Eq (IR.chooseInts n : M (List Nat)) (IR.chooseInts n)
  | 0 => SS.pure rfl
  | n + 1 => by
    simp only [IR.chooseInts]
    exact SS.bindS SS.chooseInt fun _ => SS.bindS (SS.chooseInts n) fun _ => SS.pure rfl

theorem SS.freezeVal {P : St → Prop} (v : Val) :
    SS sb o P Eq (IR.freezeVal v : M Val) (IR.freezeVal v) := by
  unfold LLVM2Lean.IR.freezeVal
  exact SS.bindS (SS.chooseInts _) fun _ => SS.pure rfl

theorem SS.asCond {P : St → Prop} (w : Nat) (why : String) (c : Val) :
    SS sb o P Eq (Val.asCond w why c : M (BitVec w)) (Val.asCond w why c) := by
  unfold Val.asCond
  refine SS.bindS (SS.asInt _ _) fun x => ?_
  cases x with
  | val _ => exact SS.pure rfl
  | poison => exact SS.throw _

variable [Who] in
/-- **A related jump**: `takeJump` reads the target block and the plain φ arguments. -/
theorem SS.takeJump {P : St → Prop} {fn : Func} {fr : FnFrame} {ρ : Env} {j : Jump}
    (hj : ∀ a ∈ j.args, OpdPlain a) :
    SS sb o P Eq (IR.takeJump fn fr ρ [] [] j : M CallFrame) (IR.takeJump fn fr ρ [] [] j) := by
  unfold LLVM2Lean.IR.takeJump
  refine SS.bindS ?_ fun _ => SS.bindS (SS.opdEvalList (by simpa using hj)) fun _ => SS.pure rfl
  unfold Func.block?
  split
  · exact SS.pure rfl
  · exact SS.throw _

end

/-! ## The steps -/

/-- Walk an `SS … Eq x x` goal of a pure instruction's value through its binds. -/
local macro "ops_walk" : tactic => `(tactic| (
  repeat' first
    | exact SS.pure rfl
    | exact SS.liftExcept _
    | exact SS.freezeVal _
    | exact SS.opdEval (opdPlain_of_opdRel (by assumption))
    | refine SS.bindS ?_ fun _ => ?_))

section
variable {sb : BlockId} {o : Orc}

/-- **A pure `.ops` step at an instruction of a related block.** -/
theorem ss_ops_pure {p : Equiv.Fragment.Prog} {m : Module}
    (hc : Equiv.Corr.CorrP p m) (fr : FnFrame) (st : List CallFrame) {fn : Func} {b : Block}
    {i : Inst} (hf : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    (hi : b.insts[fr.pc]? = some i) (hk : strInstKind i = .ops) (hpure : OpsPure i) :
    SS sb o (fun _ => True) Eq (haveI : Who := Who.main;
        (mstep (sem {} m) (.exec (.fn fr) st) : M (MState CallTarget CallFrame Ret ⊕ Ret)))
      (haveI : Who := Who.main;
        (mstep (sem {} m) (.exec (.fn fr) st) : M (MState CallTarget CallFrame Ret ⊕ Ret))) := by
  letI : Who := Who.main
  obtain ⟨d, vb, hd, hvb, ⟨sc, hC⟩, -⟩ := blk_facts hc hf hb
  obtain ⟨sc', ⟨⟨id, ins⟩, md⟩, he, hI⟩ := codeRel_get_mem hC hi
  dsimp only at hI
  cases hI with
  | op hE =>
    cases hE
    all_goals try (simp [strInstKind] at hk; done)
    all_goals try (exact hpure.elim)
    all_goals simp only [mstep, sem, fnStep, Module.func?, hf, pure_bind, Func.block?, hb, hi]
    all_goals simp only [checkInstEffect, checkCasWrite, nosyncLate, Inst.syncAtomic?, poisonInits,
      Inst.exec, pure_bind, bind_assoc]
    all_goals refine SS.map (Rv := Eq) _ _ ?_ fun _ _ h => h ▸ rfl
    all_goals try simp only [Equiv.Ops.binOp_MG_all, Equiv.Ops.select_MG_all,
      Equiv.Ops.extractValue_MG, Equiv.Ops.insertValue_MG, Equiv.Ops.extractElement_MG,
      Equiv.Ops.insertElement_MG, Equiv.Ops.shuffle_MG]
    all_goals ops_walk
  | call _ => simp only [strInstKind] at hk; split at hk <;> cases hk
  | _ => simp [strInstKind] at hk

/-- **A pure `.ops` step at a terminator of a related block** (`br`, `condBr`, `switch`,
`unreachable`). -/
theorem ss_ops_term {p : Equiv.Fragment.Prog} {m : Module}
    (hc : Equiv.Corr.CorrP p m) (fr : FnFrame) (st : List CallFrame) {fn : Func} {b : Block}
    (hf : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    (hi : b.insts[fr.pc]? = none) (hk : strTermKind b.term = .ops) :
    SS sb o (fun _ => True) Eq (haveI : Who := Who.main;
        (mstep (sem {} m) (.exec (.fn fr) st) : M (MState CallTarget CallFrame Ret ⊕ Ret)))
      (haveI : Who := Who.main;
        (mstep (sem {} m) (.exec (.fn fr) st) : M (MState CallTarget CallFrame Ret ⊕ Ret))) := by
  letI : Who := Who.main
  obtain ⟨d, vb, hd, hvb, -, bs, w, sc, ret, hT⟩ := blk_facts hc hf hb
  simp only [mstep, sem, fnStep, Module.func?, hf, pure_bind, Func.block?, hb, hi]
  generalize vb.blk_term.1.2 = vt at hT
  generalize b.term = t at hT hk ⊢
  cases hT <;> dsimp only
  case ret => simp [strTermKind] at hk
  all_goals try (simp [strTermKind] at hk; done)
  all_goals refine SS.map (Rv := Eq) _ _ ?_ fun _ _ h => h ▸ rfl
  case unreachable => simp only [ub]; exact SS.throw _
  case br hj =>
    refine SS.bindS (SS.takeJump (jumpArgs_plain hj)) fun _ => SS.pure rfl
  case condBr hj1 hj2 =>
    refine SS.bindS (SS.opdEval (opdPlain_of_opdRel (by assumption))) fun _ =>
      SS.bindS (SS.asCond _ _ _) fun cv => ?_
    split
    · exact SS.bindS (SS.takeJump (jumpArgs_plain hj1)) fun _ => SS.pure rfl
    · exact SS.bindS (SS.takeJump (jumpArgs_plain hj2)) fun _ => SS.pure rfl
  case switch sz e c dflt jd brs cs hc' hjd hcs =>
    refine SS.bindS (SS.opdEval (opdPlain_of_opdRel (by assumption))) fun _ =>
      SS.bindS (SS.asCond _ _ _) fun cv => ?_
    refine SS.bindS (SS.takeJump ?_) fun _ => SS.pure rfl
    generalize hfd : List.find? (fun x => x.fst == cv) cs = r
    cases r with
    | none => exact jumpArgs_plain hjd
    | some cj =>
      obtain ⟨_, hj⟩ := casesRel_jumpP hcs cj (List.mem_of_find?_eq_some hfd)
      exact jumpArgs_plain hj

end

/-! ## Rule 6

The instance is F5's `%2 = select i1 true, double %0, double %1` (`InstrF5Examples.iSel`), which
`InstRel` relates to Vellvm's `eSel` (`InstrF5Examples.hISel`): a pure `.ops` instruction of a
related block, `ss_ops_pure`'s case. The mutations: a `gep` is `.ops` but not pure, and a `ret`
terminator is not `.ops` (it is `.call`). -/

section Examples
open Equiv.Sim.InstrF5Examples (iSel eSel hISel x2)
open Equiv.Sim.InstrFloatEx (x0 x1)

/-- **Instance**: F5's `select` is related, of kind `.ops`, and pure. -/
theorem select_opsPure :
    Equiv.Corr.InstRel Equiv.Sim.InstrF3.AllocaSimExamples.mE [some x0, some x1] (.IId x2)
      (.INSTR_Op eSel) [] iSel ∧ strInstKind iSel = .ops ∧ OpsPure iSel :=
  ⟨hISel, rfl, trivial⟩

/-- **Instance**: `br` and `unreachable` are `.ops` terminators. -/
example (j : Jump) : strTermKind (.br j) = .ops ∧ strTermKind .unreachable = .ops := ⟨rfl, rfl⟩

/-- **Mutation**: a `gep` is `.ops` but not pure. -/
theorem not_opsPure_gep (fl : GepFlags) (t : Ty) (a : Opd) (is : List (Nat × Opd)) :
    strInstKind (.gep fl t a is) = .ops ∧ ¬ OpsPure (.gep fl t a is) :=
  ⟨rfl, id⟩

/-- **Mutation**: a `ret` is not an `.ops` terminator. -/
theorem strTermKind_ret_ne (r : Option Opd) : strTermKind (.ret r) ≠ .ops := by
  cases r <;> simp [strTermKind]

end Examples

end Equiv.Whole.ArgvStrEq
