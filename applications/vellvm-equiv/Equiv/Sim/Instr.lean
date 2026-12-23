import Equiv.Corr.Fragment
import Equiv.Sim.VInstr
import Equiv.Sim.LCfg
import Equiv.Ops.IntArith
import Equiv.Ops.IntDiv
import Equiv.Ops.IntShift
import Equiv.Ops.IntBitwise
import Equiv.Ops.CmpConv
import Equiv.Ops.Freeze
import Equiv.Ops.Agg
import Equiv.Ops.MG
import Equiv.Sim.RMap

/-!
# Instructions and terminators across `Corr`

**Proved**; `term_sim` is in `Equiv/Sim/Term.lean`. This file joins the two per-side layers,
Vellvm's (`Equiv/Sim/VInstr.lean`: `atomVal`, `opVal`, `codeLocals`, `phiVals`, the `VRun_*`
equations for any `Runner`) and LLVM2Lean's (`LLVM2Lean/IR/Spec/Block.lean`: `Opd.eval`,
`Inst.exec`, `instsB`, `termB`, `jumpB`), along the syntactic correspondence `Corr`
(`Equiv/Corr/Defs.lean`: `OpdRel`, `ExpInstRel`, `CodeRel`, `TermRel`, `PhiArgsRel`), with the
operation lemmas (`Equiv/Ops/*`) for the values.

* `EnvRel ι sc Γ l ρ`: the environments agree on the scope `sc`. Every slot of `sc` that stands
  for a Vellvm local `x` holds, in LLVM2Lean's environment `ρ`, a value related (`ValRel`, at some
  Vellvm type related to the slot's type in the typing context `Γ`, unique by `TyRel.inj`) to
  `x`'s value in Vellvm's local environment `l`. `Γ` is LLVM2Lean's context at that point
  (`Func.inCtx l ++ params`, extended by `Inst.resultTy` per instruction, `Inst.wfList`). This is
  the invariant from which the lockstep relation `R` of `equiv_F0` (`BlockLock`) is built.
* The well-formedness hypotheses (`Inst.wf`, `Inst.wfList`, `Term.wf`) are those of
  `LLVM2Lean.IR.Module.wf` (`IR/Syntax/Wf.lean`: `Module.wf` → `Func.wf` → `Block.wf`, which
  checks `Inst.wfList m (fn.inCtx l ++ b.params) 0 b.insts` and
  `Term.wf m fn l (fn.endCtx l) b.term`). LLVM2Lean's driver runs it on every module before
  execution (`prepare` in `../../llvm2lean/Interp.lean`, stage `wf`; a failing
  module is `unsupported`), so the glue takes them from the module check of the program under
  comparison.
* `opd_sim`: an F0 atom (`atomD`) and its operand have related values: `atomVal` on Vellvm's side,
  `Opd.eval` returning (`pure`) on LLVM2Lean's.
* `instr_sim`: an F0 operation (`opOkD false`: no `freeze`) and its instruction have strictly
  related results (`ResultRel.Strict`): `opVal` on Vellvm's side, `Inst.exec` as `liftExcept` of
  the same result on LLVM2Lean's, at the instruction's result type. The cases are `arith_agree`,
  `div_agree`, `shift_agree`, `bitwise_agree` (`and`/`or`/`xor`, `or disjoint`;
  `Equiv/Ops/IntBitwise.lean`, imported here), `icmp_agree`, `select_agree`, `conv_agree`, lifted
  to `MG` by `binOp_MG`, `icmpVal_int`, `select_MG`, `castVal_int`, `provRes_int`.
* `freeze_sim`: `freeze` at the value level and at the oracle `Orc.zero` only
  (`freeze_agree_zero`). **Gap**: Vellvm's runner layer has no `freeze` case (`opVal` returns
  `none` on `OP_Freeze`, its draw event is not among `Runner`'s laws), so `freeze` is not in
  `instr_sim` or `code_sim`, and F0 with `freeze` (`InF0frD`) is not covered by them. Other
  oracles are D-0037.
* `code_sim`: straight-line F0 code. Either every instruction has a value, and then Vellvm's
  `denote_code` writes them (`codeLocals`), LLVM2Lean's `instsB` reaches the terminator in the
  environment extended by the same values, and `EnvRel` holds at the extended scope
  `sc ++ codeSlots c`; or some instruction is undefined behaviour on both sides.
* `term_sim`: an F0 terminator, in the scope of the block's last instruction. Three outcomes, as
  `BlockLock`'s: a return of related values (`ret`, `ret void`); undefined behaviour on both sides
  (`unreachable`, a branch or switch on poison); or a jump on both sides to the same block, the
  target's φ-values read in the source environment (`phiVals`, `PhiArgsRel`'s operands) and
  `EnvRel` at the target's scope `sc.take inherit ++ phiIds` after the jump (`Env.jump`, `addAll`),
  given that the φ-nodes' locals are fresh for the inherited prefix (SSA, `FuncRel`).

Not here: `call_sim` (F1 calls), and the packaging of `code_sim` and `term_sim` as `BlockLock`
(defined in `Glue.lean`).

All Vellvm statements are for every `Runner` (so at every call depth, `VRunner` and `excRunner`),
and all LLVM2Lean statements for every oracle `o`, state `s`, configuration `cfg` and call target
`call` (F0 has no call), as the per-side layers are.
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.Interfaces.Params
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim.VInstr
open Equiv.Bridge (PtrMap TyRel ValRel)
open Equiv.Ops (ResultRel RetsTo vfreeze runMG)
open Equiv.Corr (OpdRel ExpInstRel CodeRel TermRel codeSlots phiIds findBlock atomD opOkD
  instrOkD termOkD)
open LLVM2Lean.IR (Env Ctx Val Opd Inst Term Block Func Module FnId Label Ret Outcome MG LHeap Who
  SemCfg CallTarget M St instsB termB leaveB)
open FVM (Orc blockStep)

set_option autoImplicit false

namespace Equiv.Sim.Instr

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-! ## The environment relation -/

mutual
/-- `TyRel` is injective: an LLVM2Lean type has at most one Vellvm counterpart (widths through
`positive.toNat`, lengths through `N.toNat`, float kinds through `fpTy?`). -/
theorem TyRel.inj' : ∀ {dt dt' : dtyp} {t t' : LLVM2Lean.IR.Ty}, TyRel dt t → TyRel dt' t' → t = t' →
    dt = dt'
  | _, _, _, _, .int _, .int _, e => by
    simp only [LLVM2Lean.IR.Ty.int.injEq] at e; rw [Pos.toNat_inj e]
  | _, _, _, _, .byte _, .byte _, e => by
    simp only [LLVM2Lean.IR.Ty.byte.injEq] at e; rw [Pos.toNat_inj e]
  | _, _, _, _, .ptr, .ptr, _ => rfl
  | _, _, _, _, .void, .void, _ => rfl
  | _, _, _, _, .fp v _ hv, .fp v' _ hv', e => by
    simp only [LLVM2Lean.IR.Ty.fp.injEq] at e; subst e
    cases v <;> cases v' <;> simp_all [Equiv.Bridge.fpTy?] <;> (subst_vars; contradiction)
  | _, _, _, _, .struct _ _ _ hs, .struct _ _ _ hs', e => by
    simp only [LLVM2Lean.IR.Ty.struct.injEq] at e; obtain ⟨rfl, rfl⟩ := e
    rw [TyRelList.inj' hs hs' rfl]
  | _, _, _, _, .arr _ _ _ h1, .arr _ _ _ h1', e => by
    simp only [LLVM2Lean.IR.Ty.arr.injEq] at e
    rw [TyRel.inj' h1 h1' e.2, Equiv.Bridge.Num.N_toNat_inj e.1]
  | _, _, _, _, .vec _ _ _ h1, .vec _ _ _ h1', e => by
    simp only [LLVM2Lean.IR.Ty.vec.injEq] at e
    rw [TyRel.inj' h1 h1' e.2, Equiv.Bridge.Num.N_toNat_inj e.1]
  | _, _, _, _, .int _, .byte _, e | _, _, _, _, .int _, .ptr, e | _, _, _, _, .int _, .void, e
  | _, _, _, _, .int _, .fp .., e | _, _, _, _, .int _, .struct .., e | _, _, _, _, .int _, .arr .., e
  | _, _, _, _, .int _, .vec .., e => nomatch e
  | _, _, _, _, .byte _, .int _, e | _, _, _, _, .byte _, .ptr, e | _, _, _, _, .byte _, .void, e
  | _, _, _, _, .byte _, .fp .., e | _, _, _, _, .byte _, .struct .., e | _, _, _, _, .byte _, .arr .., e
  | _, _, _, _, .byte _, .vec .., e => nomatch e
  | _, _, _, _, .ptr, .int _, e | _, _, _, _, .ptr, .byte _, e | _, _, _, _, .ptr, .void, e
  | _, _, _, _, .ptr, .fp .., e | _, _, _, _, .ptr, .struct .., e | _, _, _, _, .ptr, .arr .., e
  | _, _, _, _, .ptr, .vec .., e => nomatch e
  | _, _, _, _, .void, .int _, e | _, _, _, _, .void, .byte _, e | _, _, _, _, .void, .ptr, e
  | _, _, _, _, .void, .fp .., e | _, _, _, _, .void, .struct .., e | _, _, _, _, .void, .arr .., e
  | _, _, _, _, .void, .vec .., e => nomatch e
  | _, _, _, _, .fp .., .int _, e | _, _, _, _, .fp .., .byte _, e | _, _, _, _, .fp .., .ptr, e
  | _, _, _, _, .fp .., .void, e | _, _, _, _, .fp .., .struct .., e | _, _, _, _, .fp .., .arr .., e
  | _, _, _, _, .fp .., .vec .., e => nomatch e
  | _, _, _, _, .struct .., .int _, e | _, _, _, _, .struct .., .byte _, e | _, _, _, _, .struct .., .ptr, e
  | _, _, _, _, .struct .., .void, e | _, _, _, _, .struct .., .fp .., e
  | _, _, _, _, .struct .., .arr .., e | _, _, _, _, .struct .., .vec .., e => nomatch e
  | _, _, _, _, .arr .., .int _, e | _, _, _, _, .arr .., .byte _, e | _, _, _, _, .arr .., .ptr, e
  | _, _, _, _, .arr .., .void, e | _, _, _, _, .arr .., .fp .., e | _, _, _, _, .arr .., .struct .., e
  | _, _, _, _, .arr .., .vec .., e => nomatch e
  | _, _, _, _, .vec .., .int _, e | _, _, _, _, .vec .., .byte _, e | _, _, _, _, .vec .., .ptr, e
  | _, _, _, _, .vec .., .void, e | _, _, _, _, .vec .., .fp .., e | _, _, _, _, .vec .., .struct .., e
  | _, _, _, _, .vec .., .arr .., e => nomatch e
theorem TyRelList.inj' : ∀ {dts dts' : List dtyp} {ts ts' : List LLVM2Lean.IR.Ty},
    Equiv.Bridge.TyRelList dts ts → Equiv.Bridge.TyRelList dts' ts' → ts = ts' → dts = dts'
  | _, _, _, _, .nil, .nil, _ => rfl
  | _, _, _, _, .cons h1 hs, .cons h1' hs', e => by
    simp only [List.cons.injEq] at e
    rw [TyRel.inj' h1 h1' e.1, TyRelList.inj' hs hs' e.2]
  | _, _, _, _, .nil, .cons .., e | _, _, _, _, .cons .., .nil, e => nomatch e
end

/-- `TyRel` is injective (`TyRel.inj'`). -/
theorem TyRel.inj {dt dt' : dtyp} {t : LLVM2Lean.IR.Ty} (h : TyRel dt t) (h' : TyRel dt' t) :
    dt = dt' := TyRel.inj' h h' rfl

/-- **The environments agree on the scope `sc`.** `sc`, the typing context `Γ` and LLVM2Lean's
environment `ρ` have one entry per level; at a level whose slot stands for the Vellvm local `x`,
`x` has a value in `l`, related to the level's value in `ρ` at a Vellvm type related to the
level's type (there is at most one, `TyRel.inj`; a level whose type has no Vellvm counterpart
cannot be in a related scope). (A slot `none`, the result of a `void` call, constrains nothing.) -/
def EnvRel (ι : PtrMap) (sc : Equiv.Corr.Scope) (Γ : Ctx) (l : local_env) (ρ : Env) : Prop :=
  sc.length = ρ.size ∧ Γ.size = ρ.size ∧
  ∀ (lvl : Nat) (x : local_id), sc[lvl]? = some (some x) →
    ∃ (dv : dvalue) (w : Val) (t : LLVM2Lean.IR.Ty),
      Maps.lookup x l = some dv ∧ ρ[lvl]? = some w ∧ Γ[lvl]? = some t ∧
      ∃ dt, TyRel dt t ∧ ValRel ι dt dv w

/-- Nothing in scope: the empty environments agree. -/
theorem EnvRel.nil (ι : PtrMap) (l : local_env) : EnvRel ι [] #[] l #[] :=
  ⟨rfl, rfl, fun _ _ h => by simp at h⟩

/-- A fresh local `x` (not in scope) written with a related value extends the agreement. -/
theorem EnvRel.push {ι : PtrMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env} {ρ : Env}
    {x : local_id} {t : LLVM2Lean.IR.Ty} {dt : dtyp} {v : dvalue} {w : Val}
    (hE : EnvRel ι sc Γ l ρ) (hx : x ∉ sc.filterMap id) (ht : TyRel dt t) (hv : ValRel ι dt v w) :
    EnvRel ι (sc ++ [some x]) (Γ.push t) (Maps.add x v l) (ρ.push w) := by
  obtain ⟨h1, h2, h3⟩ := hE
  refine ⟨by simp [h1], by simp [h2], fun lvl y hy => ?_⟩
  by_cases hl : lvl < sc.length
  · rw [List.getElem?_append_left hl] at hy
    obtain ⟨dv, w', t', hl', hρ, hΓ, dt', ht', hv'⟩ := h3 lvl y hy
    have hxy : x ≠ y := by
      rintro rfl; exact hx (List.mem_filterMap.2 ⟨some x, List.mem_of_getElem? hy, rfl⟩)
    refine ⟨dv, w', t', by rw [Equiv.Sim.RMLaw.lookup_add_ne _ _ hxy]; exact hl', ?_, ?_, dt', ht', hv'⟩
    · rw [Array.getElem?_push]; simp [show lvl ≠ ρ.size by omega, hρ]
    · rw [Array.getElem?_push]; simp [show lvl ≠ Γ.size by omega, hΓ]
  · rw [List.getElem?_append_right (by omega)] at hy
    have hlv : lvl = sc.length := by
      rcases Nat.lt_or_ge (lvl - sc.length) 1 with h | h
      · omega
      · rw [List.getElem?_eq_none (by simpa using h)] at hy; cases hy
    subst hlv
    simp at hy; subst hy
    refine ⟨v, w, t, Equiv.Sim.RMLaw.lookup_add_eq _ _ _, ?_, ?_, dt, ht, hv⟩
    · rw [Array.getElem?_push]; simp [h1]
    · rw [Array.getElem?_push]; simp [h2, h1]

/-- A slot `none` (a `void` call's) constrains nothing: pushing any value keeps the agreement. -/
theorem EnvRel.push_none {ι : PtrMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env} {ρ : Env}
    {t : LLVM2Lean.IR.Ty} {w : Val} (hE : EnvRel ι sc Γ l ρ) :
    EnvRel ι (sc ++ [none]) (Γ.push t) l (ρ.push w) := by
  obtain ⟨h1, h2, h3⟩ := hE
  refine ⟨by simp [h1], by simp [h2], fun lvl y hy => ?_⟩
  by_cases hl : lvl < sc.length
  · rw [List.getElem?_append_left hl] at hy
    obtain ⟨dv, w', t', hl', hρ, hΓ, dt', ht', hv'⟩ := h3 lvl y hy
    refine ⟨dv, w', t', hl', ?_, ?_, dt', ht', hv'⟩
    · rw [Array.getElem?_push]; simp [show lvl ≠ ρ.size by omega, hρ]
    · rw [Array.getElem?_push]; simp [show lvl ≠ Γ.size by omega, hΓ]
  · rw [List.getElem?_append_right (by omega)] at hy
    rcases Nat.lt_or_ge (lvl - sc.length) 1 with h | h
    · have : lvl - sc.length = 0 := by omega
      rw [this] at hy; simp at hy
    · rw [List.getElem?_eq_none (by simpa using h)] at hy; cases hy

/-! ## Operands -/

section Opd
variable {H : Type} [LHeap H] [Who]

/-- **Operands.** An F0 atom and its operand, well typed at `t` in `Γ`, have related values. -/
theorem opd_sim {ι : PtrMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env} {ρ : Env}
    {dt : dtyp} {e : exp dtyp} {o : Opd} {t : LLVM2Lean.IR.Ty}
    (hE : EnvRel ι sc Γ l ρ) (hO : OpdRel m sc dt e o) (ha : atomD e = true)
    (ht : TyRel dt t) (hc : Opd.check m Γ o t = .ok ()) :
    ∃ (dv : dvalue) (w : Val), atomVal l (some dt) e = some dv ∧
      (Opd.eval ρ o : MG H Val) = pure w ∧ ValRel ι dt dv w := by
  cases hO with
  | loc hx =>
    rename_i x lvl
    obtain ⟨dv, w, t', hl, hρ, hΓ, dt', ht', hv⟩ := hE.2.2 lvl x hx
    have htt : t' = t := by
      simp only [Opd.check, hΓ] at hc
      have hc' : t' = t ∧ t.sized = true := by simpa [LLVM2Lean.IR.req] using hc
      exact hc'.1
    subst htt
    obtain rfl := TyRel.inj ht' ht
    exact ⟨dv, w, by simp [atomVal, hl], Opd.eval_loc hρ, hv⟩
  | const hK =>
  cases hK with
  | @int sz x =>
    refine ⟨_, _, rfl, by simp [Opd.eval, LLVM2Lean.IR.Const.eval]; rfl, ?_⟩
    have := ValRel.int (ι := ι) sz (Vellvm.Numeric.Integers.repr sz (Vellvm.Semantics.Attributes.denote_int_syntax x))
    rw [Equiv.Bridge.Int.toBV_repr] at this
    exact this
  | @bool b =>
    cases b
    · refine ⟨_, _, rfl, by simp [Opd.eval, LLVM2Lean.IR.Const.eval]; rfl, ?_⟩
      have h := ValRel.int (ι := ι) .xH Vellvm.Semantics.VellvmIntegers.zero
      exact h
    · refine ⟨_, _, rfl, by simp [Opd.eval, LLVM2Lean.IR.Const.eval]; rfl, ?_⟩
      have h := ValRel.int (ι := ι) .xH Vellvm.Semantics.VellvmIntegers.one
      exact h
  | @undef _ t' ht' =>
    exact ⟨_, _, rfl, by simp [Opd.eval, LLVM2Lean.IR.Const.eval], Equiv.Ops.ValRel.poisonOfDtyp ht'⟩
  | @poison _ t' ht' =>
    exact ⟨_, _, rfl, by simp [Opd.eval, LLVM2Lean.IR.Const.eval], Equiv.Ops.ValRel.poisonOfDtyp ht'⟩
  | _ => simp [atomD] at ha

end Opd

/-! ## Operations -/

/-- Every F0 integer binary operation agrees (`ibinopTr` against the Phase 3a operation lemmas):
`arith_agree`, `div_agree`, `shift_agree`, `bitwise_agree`. -/
theorem ibinop_agree (ι : PtrMap) (iop : Vellvm.Syntax.LLVMAst.ibinop) (sz : positive)
    (v₁ v₂ : dvalue) (x₁ x₂ : Val) :
    ValRel ι (.DTYPE_Base (.DTYPE_I sz)) v₁ x₁ → ValRel ι (.DTYPE_Base (.DTYPE_I sz)) v₂ x₂ →
    ResultRel.Strict ι (.DTYPE_Base (.DTYPE_I sz)) (eval_iop iop (.DTYPE_Base (.DTYPE_I sz)) v₁ v₂)
      (LLVM2Lean.IR.Val.binOp (m := Except Outcome) (Equiv.Corr.ibinopTr iop).1
        (Equiv.Corr.ibinopTr iop).2 sz.toNat x₁ x₂) := by
  have ht := TyRel.int sz
  cases iop with
  | Add nuw nsw => exact Equiv.Ops.arith_agree ι .add nuw nsw _ _ ht v₁ v₂ x₁ x₂
  | Sub nuw nsw => exact Equiv.Ops.arith_agree ι .sub nuw nsw _ _ ht v₁ v₂ x₁ x₂
  | Mul nuw nsw => exact Equiv.Ops.arith_agree ι .mul nuw nsw _ _ ht v₁ v₂ x₁ x₂
  | Shl nuw nsw => exact Equiv.Ops.shift_agree ι .shl nuw nsw false _ _ ht v₁ v₂ x₁ x₂
  | UDiv ex => exact Equiv.Ops.div_agree ι .udiv ex _ _ ht v₁ v₂ x₁ x₂
  | SDiv ex => exact Equiv.Ops.div_agree ι .sdiv ex _ _ ht v₁ v₂ x₁ x₂
  | LShr ex => exact Equiv.Ops.shift_agree ι .lshr false false ex _ _ ht v₁ v₂ x₁ x₂
  | AShr ex => exact Equiv.Ops.shift_agree ι .ashr false false ex _ _ ht v₁ v₂ x₁ x₂
  | URem => exact Equiv.Ops.div_agree ι .urem false _ _ ht v₁ v₂ x₁ x₂
  | SRem => exact Equiv.Ops.div_agree ι .srem false _ _ ht v₁ v₂ x₁ x₂
  | And => exact Equiv.Ops.bitwise_agree ι .and false _ _ ht v₁ v₂ x₁ x₂
  | Or dj => exact Equiv.Ops.bitwise_agree ι .or dj _ _ ht v₁ v₂ x₁ x₂
  | Xor => exact Equiv.Ops.bitwise_agree ι .xor false _ _ ht v₁ v₂ x₁ x₂

/-- A value related at `iN` is a scalar of width `N` (defined or poison). -/
theorem ValRel.int_shape {ι : PtrMap} {sz : positive} {v : dvalue} {w : Val}
    (h : ValRel ι (.DTYPE_Base (.DTYPE_I sz)) v w) : ∃ p, w = .int sz.toNat p := by
  cases h with
  | int _ x => exact ⟨_, rfl⟩
  | poison _ t ht =>
    simp only [Equiv.Bridge.toTy?, Option.some.injEq] at ht
    subst ht; exact ⟨_, rfl⟩

/-- A well-formed instruction's operands check at their types, and its shape is legal. -/
theorem Inst.wf_ok {m : Module} {Γ : Ctx} {i : Inst} (h : LLVM2Lean.IR.Inst.wf m Γ i = .ok ()) :
    (∀ p ∈ i.opdTys, Opd.check m Γ p.1 p.2 = .ok ()) ∧ i.shapeOk m = .ok () := by
  unfold LLVM2Lean.IR.Inst.wf at h
  cases h1 : LLVM2Lean.IR.Opd.checkAll m Γ i.opdTys with
  | error e => rw [h1] at h; cases h
  | ok u =>
    rw [h1] at h
    refine ⟨?_, h⟩
    have := h1; cases u
    unfold LLVM2Lean.IR.Opd.checkAll at this
    exact FVM.FrontendKit.Check.allOk_eq_ok.1 this

/-- LLVM2Lean's scalar integer operations never run out of memory (`.oom` comes only from
allocation): with `instr_sim`'s `y ≠ .error .oom`, a `ResultRel.Strict` result is a value or UB. -/
theorem binOp_ne_oom (op : LLVM2Lean.IR.IBinOp) (fl : LLVM2Lean.IR.IFlags) (w : Nat)
    (p : LLVM2Lean.IR.PVal w) (x : Val) :
    LLVM2Lean.IR.Val.binOp (m := Except Outcome) op fl w (.int w p) x ≠ .error .oom := by
  cases x <;> simp only [LLVM2Lean.IR.Val.binOp, LLVM2Lean.IR.Val.asInt, LLVM2Lean.IR.IBinOp.run,
    LLVM2Lean.IR.throwIllFormed] <;> (try split) <;> (try split) <;>
    simp [throwThe, MonadExceptOf.throw, Bind.bind, Except.bind, Pure.pure, Except.pure] <;> split <;> simp_all <;>
    rename_i heq <;> split at heq <;> cases heq <;> simp

section Inst
variable {H : Type} [LHeap H] [Who]

/-- **Operations.** An F0 operation without `freeze` and its instruction, well formed in `Γ`, have
strictly related results at the instruction's result type: Vellvm's `opVal`, and `Inst.exec` as
`liftExcept` of a result (so it neither reads the oracle nor changes the state). -/
theorem instr_sim {ι : PtrMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env} {ρ : Env}
    {e : exp dtyp} {i : Inst} (fp : LLVM2Lean.IR.FpCfg) (sl : LLVM2Lean.IR.I2PSlice)
    (hE : EnvRel ι sc Γ l ρ) (hI : ExpInstRel m sc e i) (hF : opOkD false e = true)
    (hw : LLVM2Lean.IR.Inst.wf m Γ i = .ok ()) :
    ∃ (r : EOU dvalue) (y : Except Outcome Val) (dt : dtyp),
      opVal l e = some r ∧ (Inst.exec ρ i [] fp sl : MG H Val) = LLVM2Lean.IR.liftExcept y ∧
      TyRel dt i.resultTy ∧ ResultRel.Strict ι dt r y ∧ y ≠ .error .oom := by
  obtain ⟨hops, hshape⟩ := Inst.wf_ok hw
  cases hI with
  | @bin iop sz e1 e2 a b h1 h2 =>
    simp only [opOkD, Bool.and_eq_true] at hF
    have hc1 := hops (a, .int sz.toNat) (by simp [LLVM2Lean.IR.Inst.opdTys])
    have hc2 := hops (b, .int sz.toNat) (by simp [LLVM2Lean.IR.Inst.opdTys])
    obtain ⟨v1, x1, hv1, he1, hr1⟩ := opd_sim (H := H) hE h1 hF.1.2 (TyRel.int sz) hc1
    obtain ⟨v2, x2, hv2, he2, hr2⟩ := opd_sim (H := H) hE h2 hF.2 (TyRel.int sz) hc2
    obtain ⟨p1, rfl⟩ := ValRel.int_shape hr1
    refine ⟨_, _, _, by simp [opVal, hv1, hv2], ?_, TyRel.int sz,
      ibinop_agree ι iop sz v1 v2 _ x2 hr1 hr2, binOp_ne_oom _ _ _ _ _⟩
    simp only [LLVM2Lean.IR.Inst.exec, he1, he2, pure_bind]
    exact Equiv.Ops.binOp_MG _ _ _ _ _ (fun _ h => by cases h)
  | @icmp ss cmp dt e1 e2 t a b ht h1 h2 =>
    simp only [opOkD, Bool.and_eq_true] at hF
    obtain ⟨⟨hint, ha1⟩, ha2⟩ := hF
    cases ht with
    | int sz => ?_
    | _ => simp [Equiv.Corr.intTyD] at hint
    have hc1 := hops (a, .int sz.toNat) (by simp [LLVM2Lean.IR.Inst.opdTys])
    have hc2 := hops (b, .int sz.toNat) (by simp [LLVM2Lean.IR.Inst.opdTys])
    obtain ⟨v1, x1, hv1, he1, hr1⟩ := opd_sim (H := H) hE h1 ha1 (TyRel.int sz) hc1
    obtain ⟨v2, x2, hv2, he2, hr2⟩ := opd_sim (H := H) hE h2 ha2 (TyRel.int sz) hc2
    obtain ⟨p1, rfl⟩ := ValRel.int_shape hr1
    obtain ⟨p2, rfl⟩ := ValRel.int_shape hr2
    refine ⟨_, _, _, by simp [opVal, hv1, hv2], ?_, TyRel.int 1,
      Equiv.Ops.icmp_agree ι cmp ss _ _ (TyRel.int sz) v1 v2 _ _ hr1 hr2,
      by simp [LLVM2Lean.IR.Val.icmp_int, Pure.pure, Except.pure]⟩
    simp only [LLVM2Lean.IR.Inst.exec, he1, he2, pure_bind, Equiv.Ops.icmpVal_int]
    have : Equiv.Corr.icmpTr cmp = Equiv.Ops.icmpPred cmp := by cases cmp <;> rfl
    rw [this]
    exact Equiv.Ops.icmp_MG _ _ _ _ _
  | @cast conv dfrom dto e0 op fl src dst a hconv hts htd h1 =>
    -- the F0 conversions, as `Equiv.Ops.ConvOp`
    obtain ⟨cop, rfl, hop, hfl⟩ : ∃ cop : Equiv.Ops.ConvOp, conv = .CONV_Pure cop.vconv ∧
        op = cop.lop ∧ fl = cop.lflags := by
      unfold Equiv.Corr.convTr at hconv
      split at hconv <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hconv
      · exact ⟨.trunc _ _, rfl, hconv.1.symm, hconv.2.symm⟩
      · exact ⟨.zext _, rfl, hconv.1.symm, hconv.2.symm⟩
      · exact ⟨.sext, rfl, hconv.1.symm, hconv.2.symm⟩
      · simp [opOkD] at hF
      · simp [opOkD] at hF
    subst hop hfl
    have hF' : Equiv.Corr.intTyD dfrom = true ∧ atomD e0 = true ∧ Equiv.Corr.intTyD dto = true := by
      cases cop <;> simpa [opOkD, Equiv.Ops.ConvOp.vconv, Bool.and_eq_true, and_assoc] using hF
    obtain ⟨hi, ha, hi'⟩ := hF'
    cases hts with
    | int sz => ?_
    | _ => simp [Equiv.Corr.intTyD] at hi
    cases htd with
    | int sz' => ?_
    | _ => simp [Equiv.Corr.intTyD] at hi'
    have hc1 := hops (a, .int sz.toNat) (by simp [LLVM2Lean.IR.Inst.opdTys])
    obtain ⟨v1, x1, hv1, he1, hr1⟩ := opd_sim (H := H) hE h1 ha (TyRel.int sz) hc1
    obtain ⟨p1, rfl⟩ := ValRel.int_shape hr1
    have hW : cop.WidthOK sz.toNat sz'.toNat := by
      have h := hshape
      cases cop <;>
        simp [LLVM2Lean.IR.Inst.shapeOk, LLVM2Lean.IR.CastOp.ok, LLVM2Lean.IR.CastOp.scalarOk,
          Equiv.Ops.ConvOp.lop, Equiv.Ops.ConvOp.WidthOK, FVM.FrontendKit.req] at h ⊢ <;> omega
    refine ⟨_, _, _, by simp [opVal, hv1], ?_, TyRel.int sz',
      Equiv.Ops.conv_agree ι cop _ _ _ _ (TyRel.int sz) (TyRel.int sz') hW v1 _ hr1,
      by simp [LLVM2Lean.IR.Val.cast_int, Pure.pure, Except.pure]⟩
    simp only [LLVM2Lean.IR.Inst.exec, he1, pure_bind, Equiv.Ops.castVal_int,
      LLVM2Lean.IR.Val.cast_int, Equiv.Ops.provRes_int]
    rfl
  | @select dc dt c e1 e2 ct t c' a b htc ht hc h1 h2 =>
    simp only [opOkD, Equiv.Corr.intAtomD, List.isEmpty_nil, Bool.true_and, Bool.and_eq_true] at hF
    obtain ⟨⟨⟨hi1, hac⟩, hi, ha1⟩, -, ha2⟩ := hF
    cases htc with
    | int szc => ?_
    | _ => simp [Equiv.Corr.i1TyD] at hi1
    cases szc <;> simp [Equiv.Corr.i1TyD] at hi1
    cases ht with
    | int sz => ?_
    | _ => simp [Equiv.Corr.intTyD] at hi
    have hcc := hops (c', .int 1) (by simp [LLVM2Lean.IR.Inst.opdTys])
    have hc1 := hops (a, .int sz.toNat) (by simp [LLVM2Lean.IR.Inst.opdTys])
    have hc2 := hops (b, .int sz.toNat) (by simp [LLVM2Lean.IR.Inst.opdTys])
    obtain ⟨vc, xc, hvc, hec, hrc⟩ := opd_sim (H := H) hE hc hac (TyRel.int .xH) hcc
    obtain ⟨v1, x1, hv1, he1, hr1⟩ := opd_sim (H := H) hE h1 ha1 (TyRel.int sz) hc1
    obtain ⟨v2, x2, hv2, he2, hr2⟩ := opd_sim (H := H) hE h2 ha2 (TyRel.int sz) hc2
    obtain ⟨pc, rfl⟩ := ValRel.int_shape hrc
    refine ⟨_, _, _, by simp [opVal, hvc, hv1, hv2], ?_, TyRel.int sz,
      Equiv.Ops.select_agree ι _ _ (TyRel.int sz) (by simp [dtyp_is_empty]) vc v1 v2 _ x1 x2 hrc hr1 hr2,
      by simp [LLVM2Lean.IR.Val.select, LLVM2Lean.IR.Val.select1, LLVM2Lean.IR.Val.asInt, Pure.pure, Except.pure, Bind.bind, Except.bind]⟩
    simp only [LLVM2Lean.IR.Inst.exec, hec, he1, he2, pure_bind]
    exact Equiv.Ops.select_MG _ _ _ _
  | freeze => simp [opOkD] at hF
  | fbin | fneg | fcmp | fpext | fptrunc | bitcastF => simp [opOkD] at hF
  | fptoi ho =>
    cases ‹Vellvm.Syntax.LLVMAst.pure_conversion› <;> simp_all [opOkD, Equiv.Corr.fptoiTr]
  | itofp ho =>
    cases ‹Vellvm.Syntax.LLVMAst.pure_conversion› <;> simp_all [opOkD, Equiv.Corr.itofpTr]
  | _ => simp [opOkD, Equiv.Corr.intTyD] at hF

/-- **`freeze`, at the oracle `Orc.zero` only** (the gap E3 in the module docstring): Vellvm's
`freeze` of the atom's value returns `r`, LLVM2Lean's `freeze` at `Orc.zero` returns `x'`,
related. Not a runner statement: Vellvm's runner layer has no `freeze` case. -/
theorem freeze_sim {ι : PtrMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env} {ρ : Env}
    {dt : dtyp} {e : exp dtyp} {t : LLVM2Lean.IR.Ty} {a : Opd}
    (hE : EnvRel ι sc Γ l ρ) (hI : ExpInstRel m sc (.OP_Freeze (dt, e)) (.freeze t a))
    (hF : opOkD true (.OP_Freeze (dt, e)) = true)
    (hw : LLVM2Lean.IR.Inst.wf m Γ (.freeze t a) = .ok ()) (s : LLVM2Lean.IR.StG H) :
    ∃ (dv r : dvalue) (x' : Val), atomVal l (some dt) e = some dv ∧ RetsTo (vfreeze dt dv) r ∧
      runMG Orc.zero (Inst.exec ρ (.freeze t a) : MG H Val) s = .ok x' ∧ ValRel ι dt r x' := by
  obtain ⟨hops, -⟩ := Inst.wf_ok hw
  cases hI with
  | freeze ht ho => ?_
  simp only [opOkD, Equiv.Corr.intAtomD, Bool.and_eq_true, Bool.true_and] at hF
  obtain ⟨hint, ha⟩ := hF
  cases ht with
  | int sz => ?_
  | _ => simp [Equiv.Corr.intTyD] at hint
  have hc := hops (a, .int sz.toNat) (by simp [LLVM2Lean.IR.Inst.opdTys])
  obtain ⟨dv, w, hv, he, hr⟩ := opd_sim (H := H) hE ho ha (TyRel.int sz) hc
  obtain ⟨r, x', hrt, hrun, hrel⟩ := Equiv.Ops.freeze_agree_zero ι (.int sz) hr s
  refine ⟨dv, r, x', hv, hrt, ?_, hrel⟩
  simpa [LLVM2Lean.IR.Inst.exec, he] using hrun

end Inst

/-! ## Calls

`call_site_sim` (with `args_sim`) and `call_resume_env` are the instruction-level facts of a call
needed by the F1 glue: the glue's lockstep enters the callee and supplies its result, so neither
takes the callee's behaviour as a premise. -/

section Call
variable {H : Type} [LHeap H] [Who]

/-- **Call arguments.** F0 arguments (integer atoms, `ArgsRel`) that check at their types have
values related pointwise: Vellvm's `atomVal`s `dvs` (`denote_call_args` reads them, no attribute)
and LLVM2Lean's `Opd.eval`s `ws`. -/
theorem args_sim {ι : PtrMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env} {ρ : Env}
    (hE : EnvRel ι sc Γ l ρ) :
    ∀ {cps : List LLVM2Lean.IR.ParamAttrs} {args : List ((dtyp × exp dtyp) × List param_attr)}
      {as : List LLVM2Lean.IR.Arg},
    Equiv.Corr.ArgsRel m sc cps args as →
    args.all (fun p => Equiv.Corr.intAtomD p.1) = true →
    (∀ a ∈ as, Opd.check m Γ a.val a.ty = .ok ()) →
    ∃ (dvs : List dvalue) (ws : List Val),
      args.mapM (fun p => atomVal l (some p.1.1) p.1.2) = some dvs ∧
      dvs.length = args.length ∧ ws.length = as.length ∧
      ∀ (j : Nat) (p : (dtyp × exp dtyp) × List param_attr) (a : LLVM2Lean.IR.Arg) (dv : dvalue) (w : Val),
        args[j]? = some p → as[j]? = some a → dvs[j]? = some dv → ws[j]? = some w →
        (Opd.eval ρ a.val : MG H Val) = pure w ∧ TyRel p.1.1 a.ty ∧ ValRel ι p.1.1 dv w
  | _, _, _, .nil, _, _ => ⟨[], [], rfl, rfl, rfl, fun j _ _ _ _ h => by simp at h⟩
  | _, _, _, @Equiv.Corr.ArgsRel.cons _ _ _ dt e pas a rest as _ _ hty ho hr, hF, hc => by
    simp only [List.all_cons, Bool.and_eq_true, Equiv.Corr.intAtomD] at hF
    obtain ⟨⟨_, ha⟩, hF'⟩ := hF
    obtain ⟨dv, w, hv, he, hrel⟩ := opd_sim (H := H) hE ho ha hty (hc a (by simp))
    obtain ⟨dvs, ws, hvs, hl1, hl2, hp⟩ :=
      args_sim hE hr hF' (fun a' h => hc a' (by simp [h]))
    refine ⟨dv :: dvs, w :: ws, by simp [hv, hvs], by simp [hl1], by simp [hl2], ?_⟩
    intro j p a' dv' w' h1 h2 h3 h4
    cases j with
    | zero =>
      simp at h1 h2 h3 h4; subst h1 h2 h3 h4; exact ⟨he, hty, hrel⟩
    | succ j => simp at h1 h2 h3 h4; exact hp j p a' dv' w' h1 h2 h3 h4

/-- **A call site** (`InstRel.call`, F0/F1's `callOkD`), in agreeing environments: the callee is
the same defined function on both sides (Vellvm's global `@s`, not an intrinsic; LLVM2Lean's
`.defined g` with `fn.name = s`), and the arguments have related values (`args_sim`). With
`beginCall_F1` (L) and `VRun_call` (V) this is the entry into the callee. -/
theorem call_site_sim {ι : PtrMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env} {ρ : Env}
    {id : instr_id} {dt : dtyp} {fe : exp dtyp} {args : List ((dtyp × exp dtyp) × List param_attr)}
    {anns : List (annotation dtyp)} {obs : List (operand_bundle dtyp)} {md : Equiv.Corr.VMd}
    {c : LLVM2Lean.IR.Call} {defs : List function_id}
    (hE : EnvRel ι sc Γ l ρ) (hI : Equiv.Corr.InstRel m sc id (.INSTR_Call (dt, fe) args anns obs) md (.call c))
    (hF : Equiv.Corr.callOkD defs id (.INSTR_Call (dt, fe) args anns obs) = true)
    (hw : LLVM2Lean.IR.Inst.wf m Γ (.call c) = .ok ()) (hnd : m.decls.size = 0) :
    ∃ (s : string) (g : FnId) (fn : Func) (dvs : List dvalue) (ws : List Val),
      fe = .EXP_Ident (.ID_Global (.Name s)) ∧
      Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic s = none ∧
      c.callee = .defined g ∧ m.funcs[g]? = some fn ∧ string.ofString fn.name = s ∧
      TyRel dt c.fty.ret ∧
      args.mapM (fun p => atomVal l (some p.1.1) p.1.2) = some dvs ∧
      dvs.length = args.length ∧ ws.length = c.args.length ∧
      ∀ (j : Nat) (p : (dtyp × exp dtyp) × List param_attr) (a : LLVM2Lean.IR.Arg) (dv : dvalue) (w : Val),
        args[j]? = some p → c.args[j]? = some a → dvs[j]? = some dv → ws[j]? = some w →
        (Opd.eval ρ a.val : MG H Val) = pure w ∧ TyRel p.1.1 a.ty ∧ ValRel ι p.1.1 dv w := by
  cases hI with
  | call hC =>
  obtain ⟨hops, hsh⟩ := Inst.wf_ok hw
  have hnmi := Equiv.Corr.callee_not_memIntr hC hF hsh
  obtain ⟨s, hfe, hint, hcal, hty, hA, -⟩ := hC
  subst hfe
  obtain ⟨g, fn, hcg, hg, hnm⟩ : ∃ g fn, c.callee = .defined g ∧ m.funcs[g]? = some fn ∧
      string.ofString fn.name = s := by
    clear hA
    generalize c.callee = ce at hcal hnmi ⊢
    cases hcal with
    | defined hg hnm => exact ⟨_, _, rfl, hg, hnm⟩
    | external hd _ => simp [hnd] at hd
    | intrinsic _ => exact absurd rfl (hnmi _)
  rw [hcg] at hA
  have hint' : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic s = none := by
    rw [hcg] at hint
    exact Equiv.Corr.callNameOk_defined hint
  have hret : TyRel dt c.fty.ret := by
    unfold Equiv.Corr.CallTyRel at hty
    split at hty
    · obtain ⟨⟨d, hd⟩, -⟩ := hty; rw [hcg] at hd; cases hd
    · exact hty.1
  have hF' : args.all (fun p => Equiv.Corr.intAtomD p.1) = true := by
    simp only [Equiv.Corr.callOkD, Bool.and_eq_true] at hF
    have h := hF.1.1.2
    rw [List.all_eq_true] at h ⊢
    intro p hp
    have := h p hp
    simp only [Bool.and_eq_true] at this
    exact this.1
  have hc : ∀ a ∈ c.args, Opd.check m Γ a.val a.ty = .ok () := fun a ha =>
    hops (a.val, a.ty) (by simp [LLVM2Lean.IR.Inst.opdTys, LLVM2Lean.IR.Call.opdTys]; exact .inr ⟨a, ha, rfl, rfl⟩)
  obtain ⟨dvs, ws, hvs, hl1, hl2, hp⟩ := args_sim (H := H) hE hA hF' hc
  exact ⟨s, g, fn, dvs, ws, rfl, hint', hcg, hg, hnm, hret, hvs, hl1, hl2, hp⟩

end Call

/-- **Resuming after a call** `id = call` whose callee returned related values `v`, `w` (at the
call's Vellvm return type `dt`, `TyRel dt c.fty.ret`): Vellvm writes `v` to `id` if it is `IId x`
(`denote_instr`'s `lwrite`; nothing for `IVoid`), LLVM2Lean pushes `w`; the environments agree at
`sc ++ [slotOf id]` and `Γ.push c.fty.ret`. `hx`: SSA, `id`'s local is not in scope. -/
theorem call_resume_env {ι : PtrMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env} {ρ : Env}
    {id : instr_id} {dt : dtyp} {c : LLVM2Lean.IR.Call} {v : dvalue} {w : Val}
    (hE : EnvRel ι sc Γ l ρ) (hx : ∀ x, id = .IId x → x ∉ sc.filterMap _root_.id)
    (ht : TyRel dt c.fty.ret) (hv : ValRel ι dt v w) :
    EnvRel ι (sc ++ [Equiv.Corr.slotOf id]) (Γ.push c.fty.ret)
      (match id with | .IId x => Maps.add x v l | .IVoid _ => l) (ρ.push w) := by
  cases id with
  | IId x => exact EnvRel.push hE (hx x rfl) ht hv
  | IVoid n => exact EnvRel.push_none hE

/-! ## Straight-line code and terminators -/

section Block
variable [Who] {cfg : SemCfg} {m : Module} {call : CallTarget → M Ret} {f : FnId} {fn : Func}

/-- An F0 operation's step is `execK` (its slice `sl`: `i2pSlice` for a conversion). -/
theorem stepI_op {sc : Equiv.Corr.Scope} {e : Equiv.Corr.VExp} {i : Inst} (hI : ExpInstRel m sc e i)
    (lb : Label) (ρ : Env) (k : Val → LLVM2Lean.IR.BMl Ret) :
    ∃ sl, LLVM2Lean.IR.stepI cfg m call f fn lb ρ k i = LLVM2Lean.IR.execK cfg.fp m.target ρ i k sl := by
  cases hI <;> exact ⟨_, rfl⟩

omit [Who] in
/-- An F0 operation's run does not read the target (`Inst.exec`'s `tgt`, LLVM2Lean
`IR/Sem/Inst.lean`, is read only by `volatile` loads and stores). -/
theorem exec_tgt_op {H : Type} [LHeap H] [Who] {sc : Equiv.Corr.Scope} {e : Equiv.Corr.VExp} {i : Inst}
    (hI : ExpInstRel m sc e i) (ρ : Env) (ur : List Nat) (fp : LLVM2Lean.IR.FpCfg)
    (sl : LLVM2Lean.IR.I2PSlice) (tgt : LLVM2Lean.IR.Target) :
    (Inst.exec ρ i ur fp sl tgt : MG H Val) = Inst.exec ρ i ur fp sl := by
  cases hI <;> rfl

omit [Who] in
/-- A non-volatile `load` does not read the target (`Inst.exec`'s `tgt` is read only by
`volatileOk`, LLVM2Lean `IR/Sem/Inst.lean`). -/
theorem exec_tgt_load {H : Type} [LHeap H] [Who] (ρ : Env) (t : LLVM2Lean.IR.Ty) (p : Opd) (a : Nat)
    (md : LLVM2Lean.IR.ValMd) (ao : Option LLVM2Lean.IR.Atomic) (sp : LLVM2Lean.IR.AccSpace)
    (ur : List Nat) (fp : LLVM2Lean.IR.FpCfg) (sl : LLVM2Lean.IR.I2PSlice) (tgt : LLVM2Lean.IR.Target) :
    (Inst.exec ρ (.load t p a false md ao sp) ur fp sl tgt : MG H Val) =
      Inst.exec ρ (.load t p a false md ao sp) ur fp sl := rfl

omit [Who] in
/-- A non-volatile `store` does not read the target (`IR/Sem/Inst.lean:670`). -/
theorem exec_tgt_store {H : Type} [LHeap H] [Who] (ρ : Env) (t : LLVM2Lean.IR.Ty) (v p : Opd) (a : Nat)
    (ao : Option LLVM2Lean.IR.Atomic) (sp : LLVM2Lean.IR.AccSpace)
    (ur : List Nat) (fp : LLVM2Lean.IR.FpCfg) (sl : LLVM2Lean.IR.I2PSlice) (tgt : LLVM2Lean.IR.Target) :
    (Inst.exec ρ (.store t v p a false ao sp) ur fp sl tgt : MG H Val) =
      Inst.exec ρ (.store t v p a false ao sp) ur fp sl := rfl

omit [Who] in
/-- `wfList` of a cons: the head, then the rest in the context extended by its type. -/
theorem wfList_cons {Γ : Ctx} {k : Nat} {i : Inst} {is : List Inst}
    (h : LLVM2Lean.IR.Inst.wfList m Γ k (i :: is) = .ok ()) :
    LLVM2Lean.IR.Inst.wf m Γ i = .ok () ∧ LLVM2Lean.IR.Inst.wfList m (Γ.push i.resultTy) (k + 1) is = .ok () := by
  simp only [LLVM2Lean.IR.Inst.wfList] at h
  cases hw : LLVM2Lean.IR.Inst.wf m Γ i with
  | error e => rw [hw] at h; simp [FVM.FrontendKit.Check.at, Except.mapError, Bind.bind, Except.bind] at h
  | ok u => cases u; rw [hw] at h; exact ⟨rfl, by simpa [FVM.FrontendKit.Check.at, Except.mapError, Bind.bind, Except.bind] using h⟩


/-- **Straight-line F0 code** (no call, no `freeze`), in scope `sc` and context `Γ`. Either every
instruction has a value: Vellvm's code writes them (`codeLocals l c = some l'`, so `VRun_code`
applies), LLVM2Lean's `instsB` reaches the terminator `t` in the environment `ρ'`, with neither
events nor a state change, and the environments agree at the extended scope and context; or some
instruction is undefined behaviour on both sides. `hN`: SSA, the locals of the scope and of the
code are distinct (from `FuncRel`, as `term_sim`'s), so a write never overwrites a local in scope.
(No out-of-memory case: F0's integer operations raise none, `instr_sim`.)

Glue obligation: derive `hN` from `FuncRel`: the block's scope `sc` (its idom's scope and its
φ-locals) followed by its code's result slots is a list of distinct locals of the function, from
`FuncRel`'s SSA clause `(d.df_args ++ d.df_instrs.blks.flatMap blockDefs).Nodup` along the
dominator scopes (`BlockRel`). -/
theorem code_sim {ι : PtrMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env} {ρ : Env}
    {c : code dtyp} {is : List Inst} (lb : Label) (t : Term) (k : Nat)
    (hE : EnvRel ι sc Γ l ρ) (hC : CodeRel m sc c is)
    (hF : c.all (fun p => instrOkD false none p.1) = true)
    (hN : ((sc ++ codeSlots c).filterMap id).Nodup)
    (hw : LLVM2Lean.IR.Inst.wfList m Γ k is = .ok ()) (o : Orc) (s : St) :
    (∃ (l' : local_env) (ρ' : Env), codeLocals l c = some l' ∧
      EnvRel ι (sc ++ codeSlots c) (Γ ++ (is.map Inst.resultTy).toArray) l' ρ' ∧
      (blockStep (instsB cfg m call f fn lb t ρ is)).run o s =
        (blockStep (termB cfg m call f fn ρ' t)).run o s) ∨
    (∃ (msg : string) (why : String),
      (∀ {T O : Type} (r : Runner T O) (va : Option _)
          (kv : Unit → CFGtop T) (st : FusedS), locals st = l →
        TauTo (r.run (ITree.bind (denote_code c va) kv) st) (raiseUB msg)) ∧
      (blockStep (instsB cfg m call f fn lb t ρ is)).run o s = .ret [] (.error (.ub why), s)) := by
  induction hC generalizing Γ l ρ k with
  | nil =>
    left
    exact ⟨l, ρ, rfl, by simpa [codeSlots] using hE, rfl⟩
  | @cons sc id ins md rest i is hI _ hR ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hF
    obtain ⟨hF1, hFr⟩ := hF
    obtain ⟨hw1, hwr⟩ := wfList_cons hw
    cases hI with
    | call _ => simp [instrOkD] at hF1
    | alloca => simp [instrOkD] at hF1
    | load => simp [instrOkD] at hF1
    | store => simp [instrOkD] at hF1
    | @op x e _ _ hER =>
    simp only [instrOkD] at hF1
    have hN' : ((sc ++ [some x]) ++ codeSlots rest).filterMap id |>.Nodup := by
      simpa [codeSlots, Equiv.Corr.slotOf] using hN
    have hx : x ∉ sc.filterMap id := by
      have := hN'; simp only [List.filterMap_append, List.append_assoc] at this
      exact fun hm => (List.nodup_append.1 this).2.2 x hm x (by simp) rfl
    obtain ⟨sl, hst⟩ := stepI_op (cfg := cfg) (call := call) (f := f) (fn := fn) hER lb ρ
      (fun v => instsB cfg m call f fn lb t (ρ.push v) is)
    obtain ⟨r, y, dt, hop, hex, hty, hrel, hoom⟩ :=
      instr_sim (H := LLVM2Lean.IR.Mem) cfg.fp sl hE hER hF1 hw1
    have hstep : ∀ (v : Val), y = .ok v →
        (blockStep (instsB cfg m call f fn lb t ρ (i :: is))).run o s =
          (blockStep (instsB cfg m call f fn lb t (ρ.push v) is)).run o s := by
      intro v hy; subst hy
      simp only [instsB, hst, LLVM2Lean.IR.execK, FVM.blockStep_lift_bind]
      rw [exec_tgt_op hER ρ [] cfg.fp sl m.target, show (Inst.exec ρ i [] cfg.fp sl : M Val) = _ from hex]; simp
    cases hrel with
    | oom => exact absurd rfl hoom
    | ub msg why =>
      right
      refine ⟨msg, why, fun r va kv st hst' => ?_, ?_⟩
      · rw [denote_code_cons, bind_bind]
        exact VRun_instr_op_ub r x e md va _ st msg (hst' ▸ hop)
      · simp only [instsB, hst, LLVM2Lean.IR.execK, FVM.blockStep_lift_bind]
        rw [exec_tgt_op hER ρ [] cfg.fp sl m.target, show (Inst.exec ρ i [] cfg.fp sl : M Val) = _ from hex]; simp
    | val v w hv =>
      have hE' := EnvRel.push hE hx hty hv
      have hl1 : instrLocals l ((IId x, INSTR_Op e), md) = some (Maps.add x v l) := by
        simp [instrLocals, hop]
      rcases ih (Γ := Γ.push i.resultTy) (k := k + 1) hE' hFr hN' hwr with
        ⟨l', ρ', hc, hE'', hb⟩ | ⟨msg, why, hv', hb⟩
      · left
        refine ⟨l', ρ', by simp [codeLocals, hl1, hc], ?_, (hstep w rfl).trans hb⟩
        simpa [codeSlots, Equiv.Corr.slotOf] using hE''
      · right
        refine ⟨msg, why, fun r va kv st hst' => ?_, (hstep w rfl).trans hb⟩
        rw [denote_code_cons, bind_bind]
        refine (VRun_instr r _ va _ st _ (hst' ▸ hl1)).trans ?_
        subst hst'
        simpa using hv' r va kv (withLocals st (Maps.add x v (locals st))) (by simp)


/-! `term_sim` (F0 terminators) is stated and proved in `Equiv/Sim/Term.lean`
(`Equiv.Sim.Term.term_sim`). -/

end Block

end Equiv.Sim.Instr
