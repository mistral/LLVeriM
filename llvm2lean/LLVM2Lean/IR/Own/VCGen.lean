import LLVM2Lean.IR.Own.Frame
import LLVM2Lean.IR.Own.CallFlat
import LLVM2Lean.IR.Spec.Tactic
import FVM.Core.Memory.VCGen
import FVM.Core.Choice.Partial
import FVM.Core.Effects.Rets

/-!
# `llvm_lvcgen`: the Core's `lvcgen` on LLVM's programs

The ownership logic proves LLVM's contracts as local triples through the lens `stL`
(`LTriple stL …`) with the Core's symbolic executor `lvcgen` (`FVM/Core/Memory/VCGen.lean`), with no
whole-state proof underneath. This module gives `lvcgen` what LLVM's programs need:

* **the block monad flattened** (`llvm_bm_flat`): a block body is a program of the block monad
  `BMl` (`ExceptT` over `M`, a jump an exception), which `lvcgen` does not walk. Its run is
  rewritten into a program of `M`: the body's definitions by their equations on a literal block
  (`fnBody`, `blockB`, `instsB`, `stepI`, `execK`, `execMemK`, `execCasK`, `termB`, `leaveB`,
  `jumpB`, `Func.block?`, the attribute `@[spec]` already gives them to `vcgen`), a lifted step
  followed by the rest (`run_liftM_bind`), a return (`run_pure`), a jump (`run_jump`), a call
  instruction wherever it sits in its block, after any instruction: its `stepI` replaced by its
  program of `M` wrapped back into the block monad before the instructions before it are unfolded
  (`stepI_call_mk`, `IR/Own/CallFlat.lean`: its `match`es over `M`'s results), and unwrapped when
  the run reaches it (`ExceptT.run_mk`), the rest flattened in its branches;
* **the memory-free steps** through LLVM's whole-state per-instruction specifications, tagged
  `@[lspec_pres]`: a specification that is the `wp` of a smaller program replaces the step by that
  program (`LTriple.ofWP`), a deterministic one by its answer (`vc_det_wp`), with no `MemPres`;
* **the memory steps** through local specifications tagged `@[lspec]`: the frame pop of a
  function's return from a frame that owns no block (`lspec_popFrame`, `TopFrameEmpty`);
* **the loads keep the state** (`fixes_loadInt`, `@[lkeeps]`): through a load's local
  specification, which owns only the bytes it reads, the walk carries the precondition's facts on
  the state (`vc_spec_bind_keep`);
* **side conditions** by the LLVM simplification set (`llvmNames`, the lemmas of
  `IR/Spec/Tactic.lean`): the walk normalises with it the precondition, the entailments and the
  hypotheses a split introduces, so an operand read in a literal environment, a literal
  attribute record or an opcode without UB leaves no branch.

`llvm_lvcgen [d…] specs [h…] invariants [I, m, …] using l…` is `llvm_bm_flat` then `lvcgen` with
the set; every clause is optional and means what it means for `lvcgen`. The target is first seen
through its reducible head (an abbreviation of the block's contract, below). A fact given in
`using` closes a leaf; it does not rewrite the program or the hypotheses: a fact that should
decide a branch (an overflow fact that removes a `poison` branch) goes in the first clause,
`llvm_lvcgen [cut, h]`, whose facts the normal form rewrites with.

**The goals left are tagged**, so that `case` addresses them (`Config.endTag`, `Config.stepTag`):
* at the block's end, by what the end is: `bb<l>` for a jump to block `l`, `ret` for a return,
  `ub` for a raised error (an instruction's UB); the entailment appends its own components (a
  conjunct, `frame` for a resource);
* a side condition of a step's specification (a hypothesis or a precondition not proved), by the
  instruction the step runs: its opcode (`load`, `store`, `gep`, …), or the step's own name
  (`loadInt`, `popFrame`) when no instruction is in sight;
* a tag met twice is numbered in order (`t`, `t_2`, …). `llvm_lvcs` (`LLVM2Lean/Kit/VC/OwnNamed.lean`)
  names the blocks after the source's labels instead.

**One declaration per block.** A function's graph is proved block by block: its blocks' contract
is named once, `abbrev BT … (l : Label) (ρ : Env) : Prop := BlockTriple stL (fnBody … f) (cut …) (μ …)
Q QE D (l, ρ)` (`FVM/Core/Memory/ProgTotal.lean`: block `l` from the cut map to `blockPost`; for a
measure into a well-founded order, `BlockTripleWF` to `blockPostWF`, assembled by
`LTriple.runBM_total_of_wf`; for a measure that reads the state, a ghost index, `BlockTripleG` to
`blockPostG`, assembled by `LTriple.runBM_total_of_ghost_wf`), each block is a lemma `theorem blk2 … : BT … 2 ρ := by llvm_lvcgen …`, and the body assembles them,
`LTriple.runBM_total_of (cut …) (μ …) Q (fun ⟨l, ρ⟩ => match l with | 0 => blk0 … | …)`. Each
block then has its own heartbeat budget and its own kernel check.
-/

open Std.WP

namespace LLVM2Lean.IR.Own

open LLVM2Lean FVM LLVM2Lean.IR FVM.Memory MemModel MemInst

/-! ## The block monad flattened -/

section
variable {w : Who}

/-- A lifted step followed by the rest of the block: the step, then the rest's run. -/
theorem run_liftM_bind {α β : Type} (x : M α) (f : α → BMl β) :
    ExceptT.run (liftM x >>= f : BMl β) = x >>= fun a => (f a).run :=
  ExceptT.run_bind_lift x f

/-- A lifted step at the end of a block. -/
theorem run_liftM {α : Type} (x : M α) :
    ExceptT.run (liftM x : BMl α) = x >>= fun a => pure (.ok a) := by
  show Except.ok <$> x = _
  rw [map_eq_pure_bind]

/-- A return of the block. -/
theorem run_pure {α : Type} (a : α) : ExceptT.run (pure a : BMl α) = pure (.ok a) := rfl

/-- A jump: the block's result is the jump. -/
theorem run_jump {α : Type} (l : Label) (ρ : Env) :
    ExceptT.run (jump l ρ : BMl α) = pure (.error (l, ρ)) := rfl

/-- A conditional of the block monad. -/
theorem run_ite {α : Type} (c : Prop) [Decidable c] (x y : BMl α) :
    ExceptT.run (if c then x else y) = if c then x.run else y.run := by
  split <;> rfl

/-- A conditional of the block monad, followed by the rest. -/
theorem run_ite_bind {α β : Type} (c : Prop) [Decidable c] (x y : BMl α) (f : α → BMl β) :
    ExceptT.run ((if c then x else y) >>= f) =
      if c then ExceptT.run (x >>= f) else ExceptT.run (y >>= f) := by
  split <;> rfl

end

/-- **The block monad flattened**: the run of a literal block's body rewritten into a program of
`M` (see the module doc). Three passes: the body down to its instructions (`stepI`, not unfolded);
every call instruction's `stepI` replaced by its program wrapped in the block monad
(`stepI_call_mk`), wherever it sits; then the instructions, each call unwrapped when the run
reaches it (`ExceptT.run_mk`). -/
macro "llvm_bm_flat" : tactic => `(tactic| (try simp only [LLVM2Lean.IR.fnBody, LLVM2Lean.IR.blockB,
  LLVM2Lean.IR.instsB, LLVM2Lean.IR.Func.block?, LLVM2Lean.IR.Own.run_liftM_bind,
  LLVM2Lean.IR.Logic.Func.blocks_mk, LLVM2Lean.IR.Logic.Block.insts_mk,
  LLVM2Lean.IR.Logic.Block.term_mk, LLVM2Lean.IR.Logic.Block.inherit_mk, List.getElem?_toArray,
  List.getElem?_cons_zero, List.getElem?_cons_succ, pure_bind]) <;>
  (try simp only [LLVM2Lean.IR.Own.stepI_call_mk]) <;>
  simp only [LLVM2Lean.IR.fnBody, LLVM2Lean.IR.blockB,
  LLVM2Lean.IR.instsB, LLVM2Lean.IR.stepI, LLVM2Lean.IR.execK, LLVM2Lean.IR.execMemK,
  LLVM2Lean.IR.execCasK, LLVM2Lean.IR.termB, LLVM2Lean.IR.leaveB, LLVM2Lean.IR.jumpB,
  LLVM2Lean.IR.Func.block?,
  LLVM2Lean.IR.Own.run_liftM_bind, LLVM2Lean.IR.Own.run_liftM, LLVM2Lean.IR.Own.run_pure,
  LLVM2Lean.IR.Own.run_jump, LLVM2Lean.IR.Own.run_ite, LLVM2Lean.IR.Own.run_ite_bind,
  LLVM2Lean.IR.Logic.Func.blocks_mk, LLVM2Lean.IR.Logic.Block.insts_mk,
  LLVM2Lean.IR.Logic.Block.term_mk, LLVM2Lean.IR.Logic.Block.inherit_mk, List.getElem?_toArray,
  List.getElem?_cons_zero, List.getElem?_cons_succ, List.push_toArray, pure_bind, bind_assoc,
  ExceptT.run_mk])

/-! ## The frame pop -/

section
variable {w : Who}

/-- The frame pop from a frame that owns no block never fails. -/
theorem triple_popFrame_top (D : DivPost Event) :
    Triple (IR.popFrame : M Unit) (fun _ s _ => TopFrameEmpty s.mem) (fun _ _ _ _ => True)
      (fun _ _ _ => False, D) := by
  refine ⟨fun o s h hs => ?_⟩
  obtain ⟨m', hm⟩ := popFrame_ok_of_empty hs
  apply (Spec.popFrame (fun _ _ _ _ => True) (fun _ _ _ => False, D)).le_wp
  show wp (liftExcept s.mem.popFrame >>= setMem) _ _ o s h
  rw [hm, M.wp_of_run (s' := s.setMem m') (a := ()) rfl]
  trivial

/-- The frame pop from a frame that owns no block pops it: the memory after it is `PopRel` of
the memory before (`IR/Own/Frame.lean`). -/
theorem triple_popFrame_rel (m₀ : Mem) :
    Triple (IR.popFrame : M Unit) (fun _ s _ => TopFrameEmpty s.mem ∧ s.mem = m₀)
      (fun _ _ s _ => PopRel m₀ s.mem) (fun _ s _ => PopRel m₀ s.mem, fun _ => True) := by
  refine ⟨fun o s h ⟨hs, hm⟩ => ?_⟩
  obtain ⟨m', hp⟩ := popFrame_ok_of_empty hs
  apply (Spec.popFrame (fun _ _ s _ => PopRel m₀ s.mem)
    (fun _ s _ => PopRel m₀ s.mem, fun _ => True)).le_wp
  show wp (liftExcept s.mem.popFrame >>= setMem) _ _ o s h
  rw [hp, M.wp_of_run (s' := s.setMem m') (a := ()) rfl]
  exact .inr (hm ▸ hp)

/-- **The frame pop at a function's return, for `lvcgen`**: from a frame that owns no block, any
owned frame `F` passes the pop, which never fails (`ltripleL_of_rel`, `keepsOwn_popRel`). -/
@[lspec] theorem lspec_popFrame (F : MProp BlockId (BlockId × Nat) (Option Byte) Live)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event)
    (D : DivPost Event) :
    LTriple stL (IR.popFrame : M Unit) (fun _ s _ r => TopFrameEmpty s.mem ∧ F r)
      (fun _ _ _ _ r => F r) QE D :=
  (ltripleL_of_rel keepsOwn_popRel (triple_popFrame_top D)
    (fun m₀ => triple_popFrame_rel m₀) F).conseq
    (fun _ _ _ _ h => ⟨⟨h.1, h.1⟩, h.2⟩) (fun _ _ _ _ _ h => h.2) (fun _ _ _ _ h => h.1.elim)

end

/-! ## Steps that keep the state -/

section
variable {w : Who}

/-- **A load keeps the state** (`memRead`: the memory read, then an answer or an error): through
the load's local specification, `lvcgen` carries the precondition's facts on the state
(`@[lkeeps]`, `vc_spec_keep`). -/
@[lkeeps] theorem fixes_loadInt {γ : Type} (f : St → γ) (n : Nat) (q : PPtr) (a : Nat) :
    Fixes f (loadInt n q a) := by
  unfold loadInt memRead getMem
  refine Fixes.bind Fixes.get' fun s => ?_
  refine Fixes.bind (Fixes.bind Fixes.get' fun _ => Fixes.pure' _) fun m => ?_
  dsimp only
  cases m.loadUB s.addrBarSet (.int n) q a with
  | ok v => rw [liftExcept_ok]; exact Fixes.pure' v
  | error e => rw [liftExcept_error]; exact Fixes.throw' e

end

/-! ## The memory-free steps: LLVM's whole-state specifications, lifted -/

attribute [lspec_pres] Spec.exec_bin Spec.binOp_int Spec.opd_loc Spec.opd_const Spec.const_int
  Spec.exec_cast Spec.castVal_zext Spec.castVal_trunc Spec.castVal_sext Spec.checkAttrs_int
  Spec.leaveU_ret Spec.exec_icmp Spec.icmpVal_int Spec.exec_gep Spec.asPtr_ptr Spec.asInt_int
  Spec.exec_load_int Spec.asCond Spec.getDefined Spec.evalList_nil Spec.evalList_cons
  Spec.valMd_apply_int

/-! ## The tactic -/

namespace Tactic

open Lean Meta Elab Tactic FVM.Memory.VCGen FVM.Memory.SepTactic

/-- The LLVM simplification set (the lemmas of `IR/Spec/Tactic.lean`), for the walk's
normalisation: the precondition, the entailments and the hypotheses of a split. -/
def llvmNames : Array Name := #[
  ``List.getElem?_toArray, ``List.getElem?_cons_zero, ``List.getElem?_cons_succ,
  ``List.push_toArray, ``List.cons_append, ``List.nil_append, ``List.append_nil,
  ``LLVM2Lean.IR.Logic.toArray_append_toArray, ``Option.some.injEq, ``forall_eq',
  ``LLVM2Lean.IR.Logic.some_eq_none_eq_false, ``LLVM2Lean.IR.Logic.none_eq_some_eq_false,
  ``Bool.false_eq_true, ``LLVM2Lean.IR.Logic.ubDec_add, ``LLVM2Lean.IR.Logic.ubDec_sub,
  ``LLVM2Lean.IR.Logic.ubDec_mul, ``LLVM2Lean.IR.Logic.ubDec_shl, ``LLVM2Lean.IR.Logic.ubDec_lshr,
  ``LLVM2Lean.IR.Logic.ubDec_ashr, ``LLVM2Lean.IR.Logic.ubDec_and, ``LLVM2Lean.IR.Logic.ubDec_or,
  ``LLVM2Lean.IR.Logic.ubDec_xor, ``LLVM2Lean.IR.Logic.ubDec_udiv, ``LLVM2Lean.IR.Logic.ubDec_urem,
  ``LLVM2Lean.IR.Logic.ubDec_sdiv, ``LLVM2Lean.IR.Logic.ubDec_srem, ``LLVM2Lean.IR.PVal.mayBe_val,
  ``LLVM2Lean.IR.PVal.mayBe_poison, ``LLVM2Lean.IR.Logic.Func.toDecl_mk,
  ``LLVM2Lean.IR.Logic.Func.blocks_mk, ``LLVM2Lean.IR.Logic.Decl.attrs_mk,
  ``LLVM2Lean.IR.Logic.Decl.paramAttrs_mk, ``LLVM2Lean.IR.Logic.Decl.retAttrs_mk,
  ``LLVM2Lean.IR.Logic.Block.inherit_mk, ``LLVM2Lean.IR.Logic.Block.insts_mk,
  ``LLVM2Lean.IR.Logic.Block.term_mk, ``LLVM2Lean.IR.Logic.Block.landing_mk,
  ``LLVM2Lean.IR.Logic.FnAttrs.nounwind_mk, ``LLVM2Lean.IR.Logic.FnAttrs.noreturn_mk,
  ``LLVM2Lean.IR.Logic.FnAttrs.norecurse_mk, ``LLVM2Lean.IR.Logic.ParamAttrs.returned_mk,
  ``LLVM2Lean.IR.Logic.ParamAttrs.writable_mk, ``LLVM2Lean.IR.Logic.ParamAttrs.deadOnUnwind_mk,
  ``LLVM2Lean.IR.Logic.ParamAttrs.deadOnReturn_mk, ``LLVM2Lean.IR.Logic.ParamAttrs.initializes_mk,
  ``List.isEmpty_cons, ``LLVM2Lean.IR.retViol_nil, ``LLVM2Lean.IR.retViol_cons_mk,
  ``LLVM2Lean.IR.returnedArgsBad_nil, ``LLVM2Lean.IR.returnedArgsBad_cons_nil,
  ``LLVM2Lean.IR.returnedArgsBad_cons_mk, ``LLVM2Lean.IR.CalleeLate.why?_empty,
  ``LLVM2Lean.IR.CalleeLate.retdBad_empty,
  ``LLVM2Lean.IR.ParamAttrs.noalias_mk,
  ``LLVM2Lean.IR.CalleeLate.of_fn, ``LLVM2Lean.IR.CalleeLate.of_decl, ``LLVM2Lean.IR.CalleeLate.norm_def,
  ``LLVM2Lean.IR.returnedParams_nil, ``LLVM2Lean.IR.returnedParams_cons_mk,
  ``Bool.true_or,
  ``Bool.or_true, ``LLVM2Lean.IR.Logic.add_m1_8, ``LLVM2Lean.IR.Logic.add_m1_16,
  ``LLVM2Lean.IR.Logic.add_m1_32, ``LLVM2Lean.IR.Logic.add_m1_64,
  ``LLVM2Lean.IR.Logic.tail_none_beq_tail, ``LLVM2Lean.IR.Logic.tail_none_beq_musttail,
  ``LLVM2Lean.IR.Logic.tail_notail_beq_tail, ``LLVM2Lean.IR.Logic.tail_notail_beq_musttail,
  ``LLVM2Lean.IR.Logic.tail_tail_beq_tail, ``LLVM2Lean.IR.Logic.tail_musttail_beq_musttail,
  ``LLVM2Lean.IR.Val.hasPoison_int_val, ``LLVM2Lean.IR.Logic.hasPoison_int_poison,
  ``LLVM2Lean.IR.Val.argRooted_int, ``LLVM2Lean.IR.Val.argRooted_unit,
  ``LLVM2Lean.IR.capRestr_nil, ``LLVM2Lean.IR.capRestr_cons_mk,
  ``LLVM2Lean.IR.CaptureAddress.all_beq_none, ``Bool.false_or, ``Bool.false_and,
  ``LLVM2Lean.IR.Logic.bits_eq, ``LLVM2Lean.IR.Logic.bits_ne, ``LLVM2Lean.IR.Logic.bits_ugt,
  ``LLVM2Lean.IR.Logic.bits_uge, ``LLVM2Lean.IR.Logic.bits_ult, ``LLVM2Lean.IR.Logic.bits_ule,
  ``LLVM2Lean.IR.Logic.bits_sgt, ``LLVM2Lean.IR.Logic.bits_sge, ``LLVM2Lean.IR.Logic.bits_slt,
  ``LLVM2Lean.IR.Logic.bits_sle, ``LLVM2Lean.IR.ParamAttrs.plain_mk,
  ``LLVM2Lean.IR.ParamAttrs.noundef_mk, ``LLVM2Lean.IR.Captures.mk_all,
  ``LLVM2Lean.IR.Captures.beq_all, ``LLVM2Lean.IR.Captures.all_address,
  ``LLVM2Lean.IR.Captures.all_provenance, ``Option.isNone_none, ``Option.isNone_some,
  ``beq_self_eq_true, ``List.isEmpty_nil, ``LLVM2Lean.IR.retBad_nil, ``LLVM2Lean.IR.retBad_cons,
  ``LLVM2Lean.IR.anyByval_nil, ``LLVM2Lean.IR.anyByval_cons, ``Option.isSome_none,
  ``Option.isSome_some, ``Bool.false_and, ``Bool.and_false, ``Bool.false_or, ``Bool.or_false,
  ``Bool.true_and, ``Bool.and_true, ``Bool.not_false, ``Bool.not_true,
  ``LLVM2Lean.IR.PVal.poisonIf_false, ``LLVM2Lean.IR.PVal.poisonIf_true,
  ``LLVM2Lean.IR.Logic.ofBool_beq_one, ``LLVM2Lean.IR.Logic.ofBool_eq_one,
  ``LLVM2Lean.IR.Logic.val_inj, ``LLVM2Lean.IR.Logic.val_ne_poison,
  ``LLVM2Lean.IR.Logic.poisonIf_eq_poison', ``LLVM2Lean.IR.Logic.poisonIf_eq_val',
  ``LLVM2Lean.IR.Logic.eval_add, ``LLVM2Lean.IR.Logic.eval_sub, ``LLVM2Lean.IR.Logic.eval_mul,
  ``LLVM2Lean.IR.Logic.eval_udiv, ``LLVM2Lean.IR.Logic.eval_sdiv, ``LLVM2Lean.IR.Logic.eval_urem,
  ``LLVM2Lean.IR.Logic.eval_srem, ``LLVM2Lean.IR.Logic.eval_shl, ``LLVM2Lean.IR.Logic.eval_lshr,
  ``LLVM2Lean.IR.Logic.eval_ashr, ``LLVM2Lean.IR.Logic.eval_and, ``LLVM2Lean.IR.Logic.eval_or,
  ``LLVM2Lean.IR.Logic.eval_xor, ``LLVM2Lean.IR.Logic.icmp_eq, ``LLVM2Lean.IR.Logic.icmp_ne,
  ``LLVM2Lean.IR.Logic.icmp_ugt, ``LLVM2Lean.IR.Logic.icmp_uge, ``LLVM2Lean.IR.Logic.icmp_ult,
  ``LLVM2Lean.IR.Logic.icmp_ule, ``LLVM2Lean.IR.Logic.icmp_sgt, ``LLVM2Lean.IR.Logic.icmp_sge,
  ``LLVM2Lean.IR.Logic.icmp_slt, ``LLVM2Lean.IR.Logic.icmp_sle, ``LLVM2Lean.IR.Logic.cast_trunc,
  ``LLVM2Lean.IR.Logic.cast_zext, ``LLVM2Lean.IR.Logic.cast_sext, ``LLVM2Lean.IR.Logic.shiftOOR_ofNat,
  ``LLVM2Lean.IR.Logic.decide_False_eq, ``LLVM2Lean.IR.Logic.decide_True_eq,
  ``LLVM2Lean.IR.Logic.allocSize_i8, ``LLVM2Lean.IR.Logic.allocSize_i16,
  ``LLVM2Lean.IR.Logic.allocSize_i32, ``LLVM2Lean.IR.Logic.allocSize_i64,
  ``LLVM2Lean.IR.Logic.allocSize_ptr, ``LLVM2Lean.IR.Logic.allocSize_arr1_i8,
  ``LLVM2Lean.IR.Logic.allocSize_arr2_i8, ``LLVM2Lean.IR.Logic.allocSize_arr4_i8,
  ``LLVM2Lean.IR.Logic.allocSize_arr8_i8, ``LLVM2Lean.IR.Logic.allocSize_arr16_i8,
  ``LLVM2Lean.IR.Logic.alignOr_1, ``LLVM2Lean.IR.Logic.alignOr_2, ``LLVM2Lean.IR.Logic.alignOr_4,
  ``LLVM2Lean.IR.Logic.alignOr_8, ``LLVM2Lean.IR.Logic.alignOr_16,
  ``LLVM2Lean.IR.Logic.maxAlloc_le_eq, ``LLVM2Lean.IR.Logic.smax_val, ``LLVM2Lean.IR.Logic.smin_val,
  ``LLVM2Lean.IR.Logic.umax_val, ``LLVM2Lean.IR.Logic.umin_val, ``LLVM2Lean.IR.Logic.abs_val,
  ``LLVM2Lean.IR.Logic.ctlz_val, ``LLVM2Lean.IR.Logic.cttz_val, ``LLVM2Lean.IR.Logic.ctpop_val,
  ``LLVM2Lean.IR.Logic.bswap_val, ``LLVM2Lean.IR.Logic.bitreverse_val, ``List.any_cons,
  ``List.any_nil, ``List.getD_nil
  ]

/-- The propositional plumbing a decided condition needs (`¬True`, `true = false`, …): `vcgen`'s
`simplifying_assumptions` closes such a branch itself, the walk's normalisation needs the rules. -/
def logicNames : Array Name := #[``not_true_eq_false, ``not_false_eq_true, ``Bool.true_eq_false,
  ``and_true, ``true_and, ``and_false, ``false_and, ``or_false, ``false_or, ``eq_self_iff_true,
  ``ne_eq, ``decide_true, ``decide_false]

/-- **The tag of a block's end** `x` (`Config.endTag`): `bb<l>` for a jump to block `l` (`jump` when `l`
is not a literal), `ret` for a return, `ub` for a raised error. -/
def endTagOf (x : Expr) : MetaM (Option Name) := do
  if x.isAppOf ``MonadExcept.throw then return some `ub
  unless x.isAppOfArity ``Pure.pure 4 do return none
  let a ← whnfR (x.getArg! 3)
  if a.isAppOfArity ``Except.ok 3 then return some `ret
  unless a.isAppOfArity ``Except.error 3 do return none
  let p := a.getArg! 2
  if p.isAppOfArity ``Prod.mk 4 then
    let l ← instantiateMVars (p.getArg! 2)
    if let some n := l.nat? <|> l.rawNatLit? then return some (Name.mkSimple s!"bb{n}")
  return some `jump

/-- **The tag of a step** (`Config.stepTag`): the opcode of the instruction it runs (the constructor
of an `Inst` argument: `load`, `store`, `gep`, …), else its head constant's own name. -/
def stepTagOf (x : Expr) : MetaM (Option Name) := do
  let last : Name → Option Name
    | .str _ s => some (Name.mkSimple s)
    | _ => none
  for a in x.getAppArgs do
    if let some c ← isConstructorApp? (← whnfR a) then
      if c.induct == ``LLVM2Lean.IR.Inst then return last c.name
  return x.getAppFn.constName?.bind last

/-- `llvm_lvcgen [d…] specs [h…] invariants […] using l…`: see the module doc; the clauses are
`lvcgen`'s (`invariants` keyed by loop, `step => (I, m)` or `step => (I, m, hwf)`, or positional). -/
syntax (name := llvmLvcgen) "llvm_lvcgen" (" [" term,* "]")? (ppSpace &"specs" " [" term,* "]")?
  (ppSpace &"invariants" " [" lvcgenInv,* "]")? (" using " term,+)? : tactic

/-- The elaborator of `llvm_lvcgen`: the target seen through its reducible head, the block monad
flattened, then `lvcgen`'s walk with the LLVM set (`llvmNames`) and the propositional
plumbing (`logicNames`), the goals left tagged (`endTagOf`, `stepTagOf`, `uniqueTags`). -/
@[tactic llvmLvcgen] def evalLlvmLvcgen : Tactic := fun stx => do
  let g ← getMainGoal
  replaceMainGoal [← g.replaceTargetDefEq (← whnfR (← instantiateMVars (← g.getType)))]
  evalTactic (← `(tactic| try llvm_bm_flat))
  withMainContext do
  let (keyed, pairs) ← invEntries (clauseArgs stx[3])
  let (names, facts) ← argTerms (optSepArgs stx[1])
  let cfg ← Config.make ((← labelled `lvcgen_unfold) ++ llvmNames ++ logicNames ++ names)
    (← elabLemmas (optSepArgs stx[4])) (← elabLemmas (clauseArgs stx[2])) keyed pairs facts
  let cfg := { cfg with endTag := endTagOf, stepTag := stepTagOf }
  let g ← getMainGoal
  let rest := (← getGoals).drop 1
  let (_, g) ← g.intros
  let left ← extract cfg g
  uniqueTags left
  setGoals (left ++ rest)

end Tactic

end LLVM2Lean.IR.Own
