import Equiv.Whole.RelF3
import Equiv.Sim.InstrF3

/-!
# The side conditions of `walk_step3` at the head instruction (W1–W4, W6)

`RelF3Lock.walk_step3` runs `InstrF3.instr_sim3` at the head instruction `((id, ins), md)` of a
block's remaining code. Five of its premises are static facts about that instruction. This file
proves them from the hypotheses in scope at `walk_step3`: `HeadF1`, `CorrWith`, `InF3D`, the
`MidBlockF3` block facts (`vblockOf`, the scope, the code split `pre ++ i :: c`, the instruction
split `isp ++ iL :: isr'`) and `isCall i = false`. Each is one line at its use:

* (W1) `instrOk_walk3`: `∃ ha, instrOkD3 false [] ha (id, ins)` (F3's block clause; the definition
  list is irrelevant for a non-call);
* (W2) `nodup_walk3`: the scope's slots, `pre`'s and `id`'s are distinct (SSA, `scope_nodup`);
* (W3) `wf_walk3`: LLVM2Lean's `Inst.wf` of the head instruction (`Func.wf`'s block clause);
* (W4) `argvFree_walk3`: the instruction does not mention `argv` (`argvUnusedD`);
* (W6) `opdPtrOk_walk3`: its operands pass `opdPtrOkD` (`ptrConstOkD`).
-/

namespace Equiv.Whole.WalkSideF3

open Equiv.Corr (CorrWith FnWit VDef VBlock VMd codeSlots slotOf InF3D instrOkD3)
open Equiv.Whole.RelF1 (HeadF1 isCallD)
open Equiv.Whole.Scope (vblockOf)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel
open LLVM2Lean.IR (Module Func Block Label Inst)
open Equiv.Whole.Glue Equiv.Whole.GlueF1
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

/-- For a non-call, `instrOkD3` does not read the definition list. -/
theorem instrOkD3_defs {fr : Bool} {defs defs' : List function_id} {ha : Bool} {id : instr_id}
    {ins : instr dtyp} (h : isCallD ins = false) :
    instrOkD3 fr defs ha (id, ins) = instrOkD3 fr defs' ha (id, ins) := by
  cases id <;> cases ins <;> simp_all [instrOkD3, isCallD]

/-- The definition of `HeadF1` is one of `q`'s, and the block of `vblockOf` one of its blocks, and
the head instruction one of the block's. -/
theorem mem_walk3 {q : mcfg dtyp} {ws : List FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue}
    {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hH : HeadF1 q ws m F genv w d cv cl) {lb : Label} {vb : VBlock} (hvb : vblockOf w d lb = some vb)
    {pre c : code dtyp} {id : instr_id} {ins : instr dtyp} {md : VMd}
    (hcodeV : vb.blk_code = pre ++ ((id, ins), md) :: c) :
    d ∈ q.m_definitions ∧ vb ∈ d.df_instrs.blks ∧ ((id, ins), md) ∈ vb.blk_code :=
  ⟨List.mem_of_getElem? hH.2.1, (Equiv.Whole.Scope.vblockOf_mem hvb).1, by rw [hcodeV]; simp⟩

/-- **(W1)** `instr_sim3`'s `hF`: the head instruction passes F3's instruction clause, with the
function's `hasAllocaD` as `ha`. -/
theorem instrOk_walk3 {q : mcfg dtyp} {ws : List FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue}
    {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hD : InF3D q) (hH : HeadF1 q ws m F genv w d cv cl) {lb : Label} {vb : VBlock}
    (hvb : vblockOf w d lb = some vb) {pre c : code dtyp} {id : instr_id} {ins : instr dtyp}
    {md : VMd} (hcodeV : vb.blk_code = pre ++ ((id, ins), md) :: c)
    (hnc : Equiv.Whole.RunHypF3.isCall ((id, ins), md) = false) :
    ∃ ha, instrOkD3 false [] ha (id, ins) = true := by
  obtain ⟨hdm, hbm, him⟩ := mem_walk3 hH hvb hcodeV
  have hok := Equiv.Corr.defOkD3_of_f3frD hD hdm
  simp only [Equiv.Corr.defOkD3, Bool.and_eq_true, List.all_eq_true] at hok
  have hbk := hok.2 vb hbm
  simp only [Equiv.Corr.blockOkD3, Bool.and_eq_true, List.all_eq_true] at hbk
  have hin := (hbk.1.2 _ him).1
  have hc : isCallD ins = false := by
    cases ins <;> simp_all [isCallD, Equiv.Whole.RunHypF3.isCall]
  exact ⟨_, (instrOkD3_defs hc).symm.trans hin⟩

/-- **(W2)** `instr_sim3`'s `hN`: SSA. The block's scope ends with its code's slots, whose locals
are distinct (`Scope.scope_nodup`), so the slots of `sc0`, of `pre` and of `id` are. -/
theorem nodup_walk3 {q : mcfg dtyp} {ws : List FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue}
    {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hC : CorrWith ws q m) (hH : HeadF1 q ws m F genv w d cv cl) {lb : Label} {vb : VBlock}
    {sc0 : Equiv.Corr.Scope} (hsc : w.scopes[lb]? = some (sc0 ++ codeSlots vb.blk_code))
    {pre c : code dtyp} {id : instr_id} {ins : instr dtyp} {md : VMd}
    (hcodeV : vb.blk_code = pre ++ ((id, ins), md) :: c) :
    (((sc0 ++ codeSlots pre) ++ [slotOf id]).filterMap _root_.id).Nodup := by
  obtain ⟨-, -, -, hW⟩ := (Equiv.Whole.Scope.of_corrWith hC hH.1).choose_spec.choose_spec
  have hNd := Equiv.Whole.Scope.scope_nodup hH.2.2.2.1 hW hsc
  rw [hcodeV] at hNd
  refine hNd.sublist (List.Sublist.filterMap _ ?_)
  simp only [codeSlots, List.map_append, List.map_cons, List.append_assoc]
  exact List.Sublist.append_left (List.Sublist.append_left
    (List.singleton_sublist.2 (List.mem_cons_self ..)) _) _

/-- **(W3)** `instr_sim3`'s `hw`: LLVM2Lean's well-formedness of the head instruction in the
block's context extended by the instructions before it (`Func.wf`'s block clause). -/
theorem wf_walk3 {ws : List FnWit} {q : mcfg dtyp} {m : Module} (hC : CorrWith ws q m)
    {f : Nat} {fn : Func} (hf : m.funcs[f]? = some fn) {lb : Label} {b : Block}
    (hb : fn.blocks[lb]? = some b) {isp isr : List Inst} {iL : Inst}
    (hins : b.insts = isp ++ iL :: isr) :
    LLVM2Lean.IR.Inst.wf m (fn.inCtx lb ++ b.params.toArray ++ (isp.map Inst.resultTy).toArray)
      iL = .ok () := by
  obtain ⟨-, -, -, hW⟩ := (Equiv.Whole.Scope.of_corrWith hC hf).choose_spec.choose_spec
  have hw0 := (LLVM2Lean.IR.Block.wf_facts (LLVM2Lean.IR.Func.wf_block hW hb)).insts
  rw [hins] at hw0
  exact (Equiv.Sim.Instr.wfList_cons (m := m) (Equiv.Sim.CodeCall.wfList_append hw0).2).1

/-- **(W4)** `instr_sim3`'s `hxa`: the head instruction does not mention `argv` (`argvUnusedD`). -/
theorem argvFree_walk3 {q : mcfg dtyp} {ws : List FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue}
    {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hD : InF3D q) (hH : HeadF1 q ws m F genv w d cv cl) {lb : Label} {vb : VBlock}
    (hvb : vblockOf w d lb = some vb) {pre c : code dtyp} {id : instr_id} {ins : instr dtyp}
    {md : VMd} (hcodeV : vb.blk_code = pre ++ ((id, ins), md) :: c) :
    ∀ y, Equiv.Corr.argvOf d = some y → Equiv.Corr.instrMentionsD y ins = false := by
  obtain ⟨hdm, hbm, him⟩ := mem_walk3 hH hvb hcodeV
  intro y hy
  exact Equiv.Corr.instr_not_mentions_argv (Equiv.Corr.argvUnusedD_of_f3frD hD hdm) hy hbm him

/-- **(W6)** `instr_sim3`'s `hP`: every operand of the head instruction passes `opdPtrOkD`
(`ptrConstOkD`). -/
theorem opdPtrOk_walk3 {q : mcfg dtyp} {ws : List FnWit} {m : Module}
    {F : Vellvm.Utils.IntMaps.IntMap function_denotation} {genv : rmap dvalue}
    {w : FnWit} {d : VDef} {cv : SegV} {cl : SegL}
    (hD : InF3D q) (hH : HeadF1 q ws m F genv w d cv cl) {lb : Label} {vb : VBlock}
    (hvb : vblockOf w d lb = some vb) {pre c : code dtyp} {id : instr_id} {ins : instr dtyp}
    {md : VMd} (hcodeV : vb.blk_code = pre ++ ((id, ins), md) :: c) :
    ∀ y ∈ Equiv.Corr.instrOpdsD ins, Equiv.Corr.opdPtrOkD y = true := by
  obtain ⟨hdm, hbm, him⟩ := mem_walk3 hH hvb hcodeV
  have hp := Equiv.Corr.ptrConstOkD_of_f3frD hD hdm
  simp only [Equiv.Corr.ptrConstOkD, List.all_eq_true, Bool.and_eq_true] at hp
  exact fun y hy => (hp vb hbm).1.2 _ him y hy

end Equiv.Whole.WalkSideF3
