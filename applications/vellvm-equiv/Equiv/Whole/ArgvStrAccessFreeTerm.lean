import Equiv.Whole.ArgvStrAccessFreeEnter
import Equiv.Whole.ArgvStrAccessFreeLeave
import Equiv.Whole.ArgvStrAccessFreeOpd

/-!
# `AccessFreeStmt`: the terminator arm of `fnStep`

`FreeArms.fnStep`'s arm past a block's last instruction (`b.insts[fr.pc]? = none`): LLVM2Lean's
`fnStep` runs the block's terminator (`Sem/Step.lean:1250-1271`). The terminator keeps the
fast path (`KeepsFree`) and returns a `StepResOk` result.

* `TermPlain`: one of the six shapes `TermRel` relates (`br`, `condBr`, `switch`, `ret none`,
  `ret (some o)`, `unreachable`) with plain operands (`OpdPlain`); `resume`, `indirectbr` and
  `invoke` are `False`. `termPlain_of_corrP` gives it at every block of a module CorrP relates
  (Forall3.get on the functions, `hR.blocks`, the `TermRel` conjunct; jump arguments through
  `JumpRel`'s `PhiArgsRel` and `opdPlain_of_opdRel`).
* The pieces: `keepsFree_takeJump` (block lookup, plain argument evaluation), `fixes_asCond`,
  `fixes_checkAttrs`, `keepsFree_leave`, `fixes_ub`; `rets_takeJump` (a jump returns a function
  frame, `EnvMemOk`) and `rets_leave` (`leave` returns a `Ret`).
* `keepsFree_fnStep_term`, `rets_fnStep_term` (under `TermPlain`), and **`freeFnStep_term`**
  (from `InF6`/`CorrP`), in the shape of the `fnStep` assembly.

The operands matter: a constant `gep` with `inrange` sets `tagged` (`Const.eval`), which leaves the
fast path. CorrP relates no such operand (`TermPlain`); rule 6 is in
`ArgvStrAccessFreeTermExamples` (`not_keepsFree_brRun_inr`).

Everything here is proved; nothing is assumed.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq

open Equiv.Ops

/-! ## Plain terminators -/

/-- A jump whose arguments are plain operands. -/
def JumpPlain (j : Jump) : Prop := ∀ a ∈ j.args, OpdPlain a

/-- A terminator `TermRel` relates: one of F6's six shapes, with plain operands. -/
def TermPlain : Term → Prop
  | .br j => JumpPlain j
  | .condBr c t e => OpdPlain c ∧ JumpPlain t ∧ JumpPlain e
  | .switch _ c d cs => OpdPlain c ∧ JumpPlain d ∧ ∀ x ∈ cs, JumpPlain x.2
  | .ret none => True
  | .ret (some o) => OpdPlain o
  | .unreachable => True
  | _ => False

theorem opdsPlain_of_phiArgsRel {m : Module} {sc src} : ∀ {phis} {os : List Opd},
    Equiv.Corr.PhiArgsRel m sc src phis os → ∀ a ∈ os, OpdPlain a
  | _, _, .nil => fun _ h => absurd h List.not_mem_nil
  | _, _, .cons _ ho _ hs => fun a ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact opdPlain_of_opdRel ho
    · exact opdsPlain_of_phiArgsRel hs a ha

theorem jumpPlain_of_jumpRel {m bs w sc src tgt} {j : Jump}
    (h : Equiv.Corr.JumpRel m bs w sc src tgt j) : JumpPlain j := by
  obtain ⟨-, -, _, -, hp⟩ := h
  exact opdsPlain_of_phiArgsRel hp

theorem jumpsPlain_of_casesRel {m bs w sc src sz} : ∀ {brs} {cs : List (BitVec sz.toNat × Jump)},
    Equiv.Corr.CasesRel m bs w sc src sz brs cs → ∀ x ∈ cs, JumpPlain x.2
  | _, _, .nil => fun _ h => absurd h List.not_mem_nil
  | _, _, .cons hj hs => fun x hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact jumpPlain_of_jumpRel hj
    · exact jumpsPlain_of_casesRel hs x hx

theorem termPlain_of_termRel {m bs w sc src ret} {vt} {t : Term}
    (h : Equiv.Corr.TermRel m bs w sc src ret vt t) : TermPlain t := by
  cases h with
  | ret _ ho => exact opdPlain_of_opdRel ho
  | retVoid _ => trivial
  | condBr hc h1 h2 => exact ⟨opdPlain_of_opdRel hc, jumpPlain_of_jumpRel h1, jumpPlain_of_jumpRel h2⟩
  | br hj => exact jumpPlain_of_jumpRel hj
  | switch hc hd hcs => exact ⟨opdPlain_of_opdRel hc, jumpPlain_of_jumpRel hd, jumpsPlain_of_casesRel hcs⟩
  | unreachable => trivial

/-- **`TermPlain` from `CorrP`**: every block terminator of a related module is plain. -/
theorem termPlain_of_corrP {p : Equiv.Fragment.Prog} {m : Module} (hc : Equiv.Corr.CorrP p m)
    {f : FnId} {fn : Func} {bk : Label} {b : Block} (hfn : m.funcs[f]? = some fn)
    (hb : fn.blocks[bk]? = some b) : TermPlain b.term := by
  obtain ⟨⟨ws, hw⟩, -⟩ := hc
  obtain ⟨d, w, -, -, hR⟩ := Equiv.Whole.CallGlue.Forall3.get hw.funcs (by simpa using hfn)
  obtain ⟨bid, vb, -, -, sc0, -, -, -, -, -, hT⟩ := hR.blocks bk b hb
  exact termPlain_of_termRel hT

/-! ## The terminator's pieces -/

section Pieces
variable [Who]

omit [Who] in
theorem keepsFree_block? (fn : Func) (l : Label) : KeepsFree (fn.block? l : M Block) := by
  unfold Func.block?; split
  · exact FixesFrom.of_fixes (Fixes.pure' _)
  · exact FixesFrom.of_fixes (Fixes.throwThe' _)

omit [Who] in
theorem fixes_asCond (w : Nat) (why : String) (v : Val) :
    Fixes afProj (v.asCond w why : M (BitVec w)) := by
  unfold Val.asCond
  refine Fixes.bind (fixes_asInt w v) fun x => ?_
  cases x
  · exact Fixes.pure' _
  · exact Fixes.throwThe' _

theorem keepsFree_takeJump (fn : Func) (fr : FnFrame) (ρ : Env) (j : Jump) (hj : JumpPlain j) :
    KeepsFree (takeJump fn fr ρ [] [] j : M CallFrame) := by
  unfold takeJump
  refine FixesFrom.bind (keepsFree_block? _ _) fun _ => ?_
  refine FixesFrom.bind (keepsFree_opdEvalList _ hj) fun _ => ?_
  exact FixesFrom.of_fixes (Fixes.pure' _)

/-- A jump's frame is a function frame, so `EnvMemOk`. -/
theorem rets_takeJump (fn : Func) (fr : FnFrame) (ρ : Env) (vis pu : List Val) (j : Jump) :
    Rets EnvMemOk (takeJump fn fr ρ vis pu j : M CallFrame) := by
  unfold takeJump
  exact Rets.bind fun _ => Rets.bind fun _ => Rets.pure trivial

theorem rets_leave (fn : Func) (ρ : Env) (r : Ret) :
    Rets StepResOk (leave fn ρ r : M StepRes) := by
  unfold leave
  repeat' (first
    | (with_reducible refine Rets.pure ?_); exact trivial
    | with_reducible refine Rets.bind fun _ => ?_
    | split
    | (dsimp only; done)
    | (dsimp only))

end Pieces

theorem jumpPlain_switch {w : Nat} {cv : BitVec w} {d : Jump} {cs : List (BitVec w × Jump)}
    (hd : JumpPlain d) (hcs : ∀ x ∈ cs, JumpPlain x.2) :
    JumpPlain (((cs.find? (·.1 == cv)).map (·.2)).getD d) := by
  cases h : cs.find? (·.1 == cv) with
  | none => exact hd
  | some x => exact hcs x (List.mem_of_find?_eq_some h)

/-! ## The terminator arm of `fnStep` -/

section Arm
variable [Who]

theorem keepsFree_fnStep_term {m : Module} {fr : FnFrame} {fn : Func} {b : Block}
    (hfn : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    (hi : b.insts[fr.pc]? = none) (hT : TermPlain b.term) :
    KeepsFree (IR.fnStep (H := Mem) {} m fr : M StepRes) := by
  simp only [IR.fnStep, Module.func?, hfn, Func.block?, hb, pure_bind, hi]
  generalize b.term = t at hT ⊢
  cases t with
  | br j =>
    exact FixesFrom.bind (keepsFree_takeJump _ _ _ j hT) fun _ =>
      FixesFrom.of_fixes (Fixes.pure' _)
  | condBr c t e =>
    refine FixesFrom.bind (keepsFree_opdEval _ hT.1) fun _ => ?_
    refine FixesFrom.bind (KeepsFree.of_afProj (fixes_asCond _ _ _)) fun cv => ?_
    refine FixesFrom.bind (keepsFree_takeJump _ _ _ _ ?_) fun _ => FixesFrom.of_fixes (Fixes.pure' _)
    split
    · exact hT.2.1
    · exact hT.2.2
  | switch w c d cs =>
    refine FixesFrom.bind (keepsFree_opdEval _ hT.1) fun _ => ?_
    refine FixesFrom.bind (KeepsFree.of_afProj (fixes_asCond _ _ _)) fun cv => ?_
    exact FixesFrom.bind (keepsFree_takeJump _ _ _ _ (jumpPlain_switch hT.2.1 hT.2.2)) fun _ =>
      FixesFrom.of_fixes (Fixes.pure' _)
  | ret o =>
    cases o with
    | none => exact keepsFree_leave _ _ _
    | some o =>
      refine FixesFrom.bind (keepsFree_opdEval _ hT) fun _ => ?_
      refine FixesFrom.bind (keepsFree_nh (fixes_checkAttrs _ _ _)) fun _ => ?_
      exact keepsFree_leave _ _ _
  | unreachable => exact keepsFree_nh (fixes_ub _)
  | _ => exact hT.elim

theorem rets_fnStep_term {m : Module} {fr : FnFrame} {fn : Func} {b : Block}
    (hfn : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    (hi : b.insts[fr.pc]? = none) (hT : TermPlain b.term) :
    Rets StepResOk (IR.fnStep (H := Mem) {} m fr : M StepRes) := by
  simp only [IR.fnStep, Module.func?, hfn, Func.block?, hb, pure_bind, hi]
  generalize b.term = t at hT ⊢
  cases t with
  | br j => exact Rets.bind_of (rets_takeJump _ _ _ _ _ _) fun _ h => Rets.pure h
  | condBr c t e =>
    exact Rets.bind fun _ => Rets.bind fun _ =>
      Rets.bind_of (rets_takeJump _ _ _ _ _ _) fun _ h => Rets.pure h
  | switch w c d cs =>
    exact Rets.bind fun _ => Rets.bind fun _ =>
      Rets.bind_of (rets_takeJump _ _ _ _ _ _) fun _ h => Rets.pure h
  | ret o =>
    cases o with
    | none => exact rets_leave _ _ _
    | some o => exact Rets.bind fun _ => Rets.bind fun _ => rets_leave _ _ _
  | unreachable => exact Rets.throw _
  | _ => exact hT.elim

end Arm

/-- **The terminator arm of `FreeArms.fnStep`** at F6: past the block's last instruction
(`hi`), the frame step keeps the fast path and returns a `StepResOk` result. -/
theorem freeFnStep_term {p : Equiv.Fragment.Prog} {m : Module} (_hp : Equiv.Fragment.InF6 p)
    (hc : Equiv.Corr.CorrP p m) {fr : FnFrame} {fn : Func} {b : Block}
    (hfn : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    (hi : b.insts[fr.pc]? = none) :
    (letI : Who := Who.main; KeepsFree (IR.fnStep (H := Mem) {} m fr : M StepRes)) ∧
    (letI : Who := Who.main; Rets StepResOk (IR.fnStep (H := Mem) {} m fr : M StepRes)) :=
  letI : Who := Who.main
  have hT := termPlain_of_corrP hc hfn hb
  ⟨keepsFree_fnStep_term hfn hb hi hT, rets_fnStep_term hfn hb hi hT⟩

end Equiv.Whole.ArgvStrEq
