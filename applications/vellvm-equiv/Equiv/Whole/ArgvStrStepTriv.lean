import Equiv.Whole.ArgvStrStepKitOpd
import Equiv.Whole.FopSimF6
import Equiv.Sim.InstrF5Examples

/-!
# The `.triv` piece of `StepStrSimStmt`

`stepStrOn_triv : StepStrOn .triv` (`ArgvStrStepKind`). A machine step of kind `.triv`
(`strKind`) is one of these:

| machine state | step (`mstep (sem {} m)`) | here |
|---|---|---|
| `.exec (.fn fr) _` with no function `fr.fn`, or no block `fr.blk` | `Module.func?` or `Func.block?` throws `illFormed` | `MemFree` |
| `.exec (.env e) _` with `e.exit = none` and no declaration `e.decl` | `Module.decl?` throws `illFormed` | `MemFree` |
| `.ret r []` | the machine halts with `r` | `SS.pure` |
| `fbin`/`fneg`/`fcmp`/`fcast` at `pc` | `checkInstEffect`, `checkCasWrite`, `poisonInits`, `nosyncLate` are `pure`; `Inst.exec` evaluates the operands and runs `fbinVal`/`fnegVal`/`fcmpVal`/`fcastVal` | `SS.fbinVal` … `SS.fcastVal` |
| any other `.triv` instruction or terminator | not related by `CorrP` | `ss_triv_inst`, `triv_call_none`, `triv_term_none` |

**The float instructions.** None of them reads or writes memory. Their values read the
operands (plain, `opdPlain_of_opdRel`), the `Val` accessors (`SS.asInt`) and one internal choice
(`pick`, a `decode` of the `int` oracle at the state's counter; `SS.decode`). `ArgvStrEq` keeps the
counters, so both sides read the same answer. `fbin`'s contractions are `[]`: `ExpInstRel.fbin`
gives `cs = []` when `contract` is not among the flags, and `fbin` has no fast-math flag
(`FopSimF6.fop_facts6`, `opOkD5`'s `fm.isEmpty`).

**Not related.** `bitextract`, `bitinsert`, `cmpxchg`, `atomicrmw`, `fence`, an indirect call, a
call of an intrinsic other than `memcpy`/`memmove`/`memset` (`memIntr?`), and the terminators
`invoke`, `resume`, `indirectbr`: `InstRel`/`ExpInstRel`/`CalleeRel`/`TermRel` have no constructor
for them.

**Shared lemmas.** `constPlain_of_zero`, `constPlain_of_constRel`, `constsPlain_of_constsRel` and
`opdPlain_of_opdRel` live here, the lowest file of the `ArgvStrStep` import chain that needs them;
`ArgvStrStepOpsPure`, `ArgvStrStepOpsRec`/`Cast` and `ArgvStrBundles` use them.
`codeRel_get_mem` also gives the instruction's membership in the Vellvm block;
`ArgvStrBundles.codeRel_get` is its corollary.

Rule 6: the instance is `snan.ll`'s `fadd` (`strInstKind_fbin`: related by `InstRel` and of kind
`.triv`, and `SS.fbinVal` at its operands); the mutations are `strInstKind_add_ne` (an integer
`add` is `.ops`) and `not_calleeRel_indirect` (an indirect callee is related to nothing).

Everything here is proved; nothing is assumed.
-/

open LLVM2Lean FVM LLVM2Lean.IR FVM.SemM

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq

open Equiv.Whole (ReachL mainIdx)
open Equiv.Whole.F6 (RunHypF6 oracleOf6)
open Equiv.Corr (ConstRel ConstsRel ZeroConst OpdRel InstRel ExpInstRel CodeRel CallRel CalleeRel
  TermRel)

section
variable {sb : BlockId} {o : Orc}

/-! ## Kit additions -/

/-- **Bind on one computation** (both sides run the same `x >>= f`). -/
theorem SS.bindS {α γ : Type} {P : St → Prop} {x : M α} {f : α → M γ}
    (hx : SS sb o P Eq x x) (hf : ∀ a, SS sb o (fun _ => True) Eq (f a) (f a)) :
    SS sb o P Eq (x >>= f) (x >>= f) :=
  SS.bind' hx fun a _ h => h ▸ hf a

/-- **A decoded internal choice** reads the same answer on both sides (the counters are equal). -/
theorem SS.decode {α : Type} {P : St → Prop} (k : ChoiceKind) (dec : Nat → α) :
    SS sb o P Eq (FVM.decode k dec : M α) (FVM.decode k dec) := by
  intro s s' _ hs hB
  have ht : HasTicks.tick s' k = HasTicks.tick s k := by
    unfold HasTicks.tick; rw [show HasTicks.ticks s' = HasTicks.ticks s from hs.ticks]
  refine ⟨fun l r t h => ?_, fun d h => ?_⟩
  · rw [run_decode] at h; cases h
    refine ⟨_, _, run_decode _ _ _ _, ?_, hs.bump _, hB⟩
    show _ = _
    rw [ht]
  · rw [run_decode] at h; cases h

/-- `pick`: one decoded choice, or a value. -/
theorem SS.pick {w : Nat} {P : St → Prop} (fp : FpCfg) (cs : List (BitVec w)) :
    SS sb o P Eq (IR.pick fp cs : M (PVal w)) (IR.pick fp cs) := by
  unfold LLVM2Lean.IR.pick; split
  · exact SS.decode _ _
  · exact SS.pure rfl

/-- Walk an `SS … Eq x x` goal through its binds, `if`s and matches. -/
local macro "ss_walk" : tactic => `(tactic| (
  repeat' first
    | exact SS.pure rfl
    | exact SS.throw _
    | exact SS.asInt _ _
    | exact SS.pick _ _
    | exact SS.decode _ _
    | exact SS.opdEval (by assumption)
    | refine SS.bindS ?_ fun _ => ?_
    | (dsimp only; split)
    | split
    | (simp only [unsupported, throwIllFormed]; exact SS.throw _)))

theorem SS.fbinVal {P : St → Prop} (fp : FpCfg) (op : FBinOp) (fl : FFlags) (f : FTy) (a b : Val) :
    SS sb o P Eq (IR.fbinVal fp op fl f a b : M Val) (IR.fbinVal fp op fl f a b) := by
  unfold LLVM2Lean.IR.fbinVal; ss_walk

theorem SS.fnegVal {P : St → Prop} (fp : FpCfg) (fl : FFlags) (f : FTy) (a : Val) :
    SS sb o P Eq (IR.fnegVal fp fl f a : M Val) (IR.fnegVal fp fl f a) := by
  unfold LLVM2Lean.IR.fnegVal; ss_walk

theorem SS.fcmpVal {P : St → Prop} (q : FCmpPred) (fl : FFlags) (f : FTy) (a b : Val) :
    SS sb o P Eq (IR.fcmpVal q fl f a b : M Val) (IR.fcmpVal q fl f a b) := by
  unfold LLVM2Lean.IR.fcmpVal; ss_walk

theorem SS.fcastVal {P : St → Prop} (fp : FpCfg) (op : FCastOp) (fl : FFlags) (nn : Bool)
    (src dst : Ty) (v : Val) :
    SS sb o P Eq (IR.fcastVal fp op fl nn src dst v : M Val) (IR.fcastVal fp op fl nn src dst v) := by
  unfold LLVM2Lean.IR.fcastVal; ss_walk

end

/-! ## Static facts of a related module -/

theorem constPlain_of_zero {t : Ty} {c : Const} (h : ZeroConst t c) : ConstPlain c := by
  cases h
  · exact .zero _
  · exact .int _ _
  · exact .null _

mutual
/-- **A constant `ConstRel` relates is plain** (`ConstPlain`): `ConstRel` relates exactly the
constants `ConstPlain` lists (`ArgvStrStepKitOpd`'s module docstring). -/
theorem constPlain_of_constRel {m : Module} :
    ∀ {dt e} {c : Const}, ConstRel m dt e c → ConstPlain c
  | _, _, _, .int => .int _ _
  | _, _, _, .bool => .int _ _
  | _, _, _, .undef _ => .undef _
  | _, _, _, .poison _ => .poison _
  | _, _, _, .zero _ hz => constPlain_of_zero hz
  | _, _, _, .null => .null _
  | _, _, _, .fp _ _ => .fp _ _
  | _, _, _, .func _ _ => .func _
  | _, _, _, .global _ _ => .global _ _
  | _, _, _, .decl _ _ _ => .decl _
  | _, _, _, .struct _ hs => .struct _ _ (constsPlain_of_constsRel hs)
  | _, _, _, .packedStruct _ hs => .struct _ _ (constsPlain_of_constsRel hs)
  | _, _, _, .array _ _ _ _ hs => .arr _ _ (constsPlain_of_constsRel hs)
  | _, _, _, .cstring _ _ _ hs => .arr _ _ (constsPlain_of_constsRel hs)
  | _, _, _, .vector _ _ _ hs => .vec _ _ (constsPlain_of_constsRel hs)
  | _, _, _, .splat _ _ _ hcs => .vec _ _ (fun c hc => constPlain_of_constRel (hcs c hc))

theorem constsPlain_of_constsRel {m : Module} : ∀ {es} {cs : List Const},
    ConstsRel m es cs → ∀ c ∈ cs, ConstPlain c
  | _, _, .nil => fun _ h => absurd h List.not_mem_nil
  | _, _, .cons h hs => fun c hc => by
    rcases List.mem_cons.1 hc with rfl | hc
    · exact constPlain_of_constRel h
    · exact constsPlain_of_constsRel hs c hc
end

/-- An operand `OpdRel` relates is plain. -/
theorem opdPlain_of_opdRel {m : Module} {sc dt e} {a : Opd} (h : OpdRel m sc dt e a) :
    OpdPlain a := by
  cases h with
  | loc _ => exact .inl ⟨_, rfl⟩
  | const hc => exact .inr ⟨_, rfl, constPlain_of_constRel hc⟩

/-- Every instruction of related straight-line code is related, to a member of the Vellvm code. -/
theorem codeRel_get_mem {m : Module} : ∀ {sc code} {is : List Inst}, CodeRel m sc code is →
    ∀ {pc : Nat} {i : Inst}, is[pc]? = some i →
      ∃ sc' e, e ∈ code ∧ InstRel m sc' e.1.1 e.1.2 e.2 i
  | _, _, _, .nil, _, _, h => by simp at h
  | _, _, _, .cons hI _ _, 0, _, h => by
    simp at h; subst h; exact ⟨_, _, List.mem_cons_self .., hI⟩
  | _, _, _, .cons _ _ hs, pc + 1, _, h => by
    obtain ⟨sc', e, he, hI⟩ := codeRel_get_mem hs (pc := pc) (by simpa using h)
    exact ⟨sc', e, List.mem_cons_of_mem _ he, hI⟩

/-- **A block of a related module**: its Vellvm block, of a definition of `lower p`, with related
code and terminator. -/
theorem blk_facts {p : Equiv.Fragment.Prog} {m : Module} (hc : Equiv.Corr.CorrP p m) {f : FnId}
    {fn : Func} {bk : Label} {b : Block} (hf : m.funcs[f]? = some fn) (hb : fn.blocks[bk]? = some b) :
    ∃ (d : Equiv.Corr.VDef) (vb : Equiv.Corr.VBlock), d ∈ (Equiv.Corr.lower p).m_definitions ∧
      vb ∈ d.df_instrs.blks ∧ (∃ sc, CodeRel m sc vb.blk_code b.insts) ∧
      ∃ bs w sc ret, TermRel m bs w sc vb.blk_id ret vb.blk_term.1.2 b.term := by
  obtain ⟨⟨ws, hw⟩, -⟩ := hc
  obtain ⟨d, w, hd, -, hR⟩ := Equiv.Whole.CallGlue.Forall3.get hw.funcs (by simpa using hf)
  obtain ⟨bid, vb, -, hvb, sc0, -, -, -, hC, -, hT⟩ := hR.blocks bk b hb
  exact ⟨d, vb, List.mem_of_getElem? hd, List.mem_of_find?_eq_some hvb, ⟨_, hC⟩, _, _, _, _, hT⟩

/-- A terminator of kind `.triv` (`invoke`, `resume`, `indirectbr`) is related to nothing. -/
theorem triv_term_none {m : Module} {bs w sc src ret vt} {t : Term}
    (hT : TermRel m bs w sc src ret vt t) : strTermKind t ≠ .triv := by
  cases hT <;> simp [strTermKind]

/-- A call of kind `.triv` (indirect, or an intrinsic other than the memory ones) is related to
nothing. -/
theorem triv_call_none {m : Module} {sc md dt fv args anns obs} {c : Call}
    (hC : CallRel m sc md dt fv args anns obs c) : strInstKind (.call c) ≠ .triv := by
  obtain ⟨s, -, -, hCal, -⟩ := hC
  simp only [strInstKind]
  generalize c.callee = ce at hCal
  cases hCal with
  | defined _ _ => simp
  | external _ _ => simp
  | intrinsic h =>
    unfold Equiv.Corr.memIntr? at h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> subst h <;> simp

/-! ## The step -/

section
variable {sb : BlockId} {o : Orc}

/-- The run of a frame step that throws, or halts, at once: `MemFree`. -/
private theorem memFree_const {α : Type} {x : M α} {r : Except Outcome α}
    (h : ∀ o s, x.run o s = .ret [] (r, s)) : MemFree x :=
  fun o s => ⟨r, h o s, fun m => h o (s.setMem m)⟩

/-- **A `.triv` step at an instruction of a related block** (the float instructions; every other
`.triv` instruction is related to nothing). -/
theorem ss_triv_inst {p : Equiv.Fragment.Prog} {m : Module} (hp : Equiv.Fragment.InF6 p)
    (hc : Equiv.Corr.CorrP p m) (fr : FnFrame) (st : List CallFrame) {fn : Func} {b : Block}
    {i : Inst} (hf : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    (hi : b.insts[fr.pc]? = some i) (hk : strInstKind i = .triv) :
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
    all_goals simp only [mstep, sem, fnStep, Module.func?, hf, pure_bind, Func.block?, hb, hi]
    all_goals simp only [checkInstEffect, checkCasWrite, nosyncLate, Inst.syncAtomic?, poisonInits,
      Inst.exec, pure_bind, bind_assoc]
    case fbin fop fm v e1 e2 op f a b cs hop hfv hfm hcs ha hb =>
      have hok := Equiv.Whole.FopSimF6.fop_facts6 hp hd hvb he rfl
      have hfm0 : fm.isEmpty = true := by
        simp only [Equiv.Corr.opOkD5, Equiv.Corr.opOkD, Bool.false_or, Bool.and_eq_true] at hok
        exact hok.1.1.1.2
      have : cs = [] := hcs (by cases fm <;> simp_all)
      subst this
      have ha' := opdPlain_of_opdRel ha
      have hb' := opdPlain_of_opdRel hb
      refine SS.map (Rv := Eq) _ _ ?_ fun _ _ h => h ▸ rfl
      simp only [fbinCVal]
      refine SS.bindS (SS.opdEval ha') fun _ => SS.bindS (SS.opdEval hb') fun _ =>
        SS.bindS (SS.fbinVal _ _ _ _ _ _) fun _ => SS.pure rfl
    case fneg fm v e f a hfv hfm ha =>
      refine SS.map (Rv := Eq) _ _ ?_ fun _ _ h => h ▸ rfl
      exact SS.bindS (SS.opdEval (opdPlain_of_opdRel ha)) fun _ =>
        SS.bindS (SS.fnegVal _ _ _ _) fun _ => SS.pure rfl
    case fcmp c fm v e1 e2 f a b hfv hfm ha hb =>
      refine SS.map (Rv := Eq) _ _ ?_ fun _ _ h => h ▸ rfl
      exact SS.bindS (SS.opdEval (opdPlain_of_opdRel ha)) fun _ =>
        SS.bindS (SS.opdEval (opdPlain_of_opdRel hb)) fun _ =>
        SS.bindS (SS.fcmpVal _ _ _ _ _) fun _ => SS.pure rfl
    all_goals
      rename_i ha
      refine SS.map (Rv := Eq) _ _ ?_ fun _ _ h => h ▸ rfl
      exact SS.bindS (SS.opdEval (opdPlain_of_opdRel ha)) fun _ =>
        SS.bindS (SS.fcastVal _ _ _ _ _ _ _) fun _ => SS.pure rfl
  | call hCl => exact absurd hk (triv_call_none hCl)
  | _ => simp [strInstKind] at hk

/-- **The `.triv` piece.** -/
theorem stepStrOn_triv : StepStrOn .triv := by
  intro p m f fn hp hc _ _ _ _ _ s1 _
  apply stepStrSim_of_SSAt
  rintro ⟨c, s⟩ x' ⟨-, hk⟩ hxx
  refine SS.toAt (P := fun _ => True) ?_ trivial hxx.2.1 hxx.2.2
  letI : Who := Who.main
  dsimp only at hk ⊢
  match c with
  | .call _ _ => simp [strKind] at hk
  | .ret r [] =>
    exact SS.of_memFree (memFree_const (r := .ok (.inr r)) fun o s => by
      (simp only [mstep, SemM.run_pure]) <;> rfl)
  | .ret _ (_ :: _) => simp [strKind] at hk
  | .exec (.fn fr) st =>
    cases hf : m.funcs[fr.fn]? with
    | none =>
      exact SS.of_memFree (memFree_const fun o s => by
        simp only [mstep, sem, fnStep, Module.func?, hf]; rfl)
    | some fn' =>
      cases hb : fn'.blocks[fr.blk]? with
      | none =>
        exact SS.of_memFree (memFree_const fun o s => by
          simp only [mstep, sem, fnStep, Module.func?, hf, pure_bind, Func.block?, hb]; rfl)
      | some b =>
        cases hi : b.insts[fr.pc]? with
        | some i =>
          simp only [strKind, hf, hb, hi] at hk
          exact ss_triv_inst hp hc fr st hf hb hi hk
        | none =>
          simp only [strKind, hf, hb, hi] at hk
          obtain ⟨_, _, -, -, -, _, _, _, _, hT⟩ := blk_facts hc hf hb
          exact absurd hk (triv_term_none hT)
  | .exec (.env e) st =>
    cases hx : e.exit with
    | some _ => simp [strKind, hx] at hk
    | none =>
      cases hd : m.decls[e.decl]? with
      | none =>
        exact SS.of_memFree (memFree_const fun o s => by
          simp only [mstep, sem, envStep, hx, Module.decl?, hd]; rfl)
      | some dc =>
        simp only [strKind, hx, hd] at hk
        simp only [Option.isSome_none, Bool.false_eq_true, ite_false] at hk
        split at hk <;> cases hk

end

/-! ## Rule 6

The instance is `snan.ll`'s `%2 = fadd double %0, %1` (`InstrFloatEx.iAdd`), which `InstRel`
relates to Vellvm's `eAdd` (`InstrF5Examples.hIF`): it is a `.triv` instruction of a related block
(`ss_triv_inst`'s case), and its value step is `SS` at its own operands (`SS.fbinVal`). The halt
`.ret r []` is the other reached `.triv` step. The mutations: an integer `add` is `.ops`, not
`.triv`, and an indirect callee is related to nothing, so `triv_call_none` has content. -/

section Examples
open Equiv.Sim.InstrFloatEx (iAdd eAdd x0 x1)
open Equiv.Sim.InstrF5Examples (hIF x2)

/-- **Instance**: `snan.ll`'s `fadd` is related and of kind `.triv`. -/
theorem strInstKind_fbin :
    Equiv.Corr.InstRel Equiv.Sim.InstrF3.AllocaSimExamples.mE [some x0, some x1] (.IId x2)
      (.INSTR_Op eAdd) [] iAdd ∧ strInstKind iAdd = .triv :=
  ⟨hIF, rfl⟩

/-- **Instance**: its value step at `sNaN(1)`, `3.14`'s bits, as `SS` on any states. -/
example (sb : BlockId) (o : Orc) : haveI : Who := Who.main;
    SS sb o (fun _ => True) Eq
      (IR.fbinVal {} .fadd {} .double (.int 64 (.val 0x7FF0000000000001)) (.int 64 (.val 0x40091EB851EB851F)) : M Val)
      (IR.fbinVal {} .fadd {} .double (.int 64 (.val 0x7FF0000000000001)) (.int 64 (.val 0x40091EB851EB851F))) :=
  SS.fbinVal _ _ _ _ _ _

/-- **Instance**: a halted machine is a `.triv` step. -/
example (m : Module) (r : Ret) : strKind m (.ret r []) = .triv := rfl

/-- **Mutation**: an integer `add` is not `.triv` (it is `.ops`). -/
theorem strInstKind_add_ne : strInstKind (.bin .add {} 64 (.loc 0) (.loc 1)) ≠ .triv := by
  decide

/-- **Mutation**: an indirect callee is related to nothing. -/
theorem not_calleeRel_indirect (m : Module) (s) (q : Opd) :
    ¬ CalleeRel m s (.indirect q) := nofun

end Examples

end Equiv.Whole.ArgvStrEq
