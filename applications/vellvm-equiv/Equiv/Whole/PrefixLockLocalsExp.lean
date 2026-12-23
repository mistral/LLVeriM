import Equiv.Whole.PrefixLockLocalsTree

/-!
# Expressions and terminators keep the locals stack's tail

An expression's denotation `denote_exp t e`
has no stack push or pop event (`NFE`), so the `CFGtop` tree `denote_exp' t e` is `NF`. Every
terminator other than `invoke` denotes an `NF` tree; with `vrun_tail` this gives
`runsTo_term_locals` (in `PrefixLockLocalsStep`).
-/

namespace Equiv.Whole.PrefixLockLocalsExp

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Whole.PrefixLockLocalsTree

set_option autoImplicit false

theorem NFE.raise {X : Type} (m : string) : NFE (Vellvm.Semantics.LLVMEvents.raise m : MCFGtop X) := by
  simp only [Vellvm.Semantics.LLVMEvents.raise, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis]
  exact .vis _ _ rfl fun y => nomatch y

theorem NFE.raiseUB {X : Type} (m : string) : NFE (Vellvm.Semantics.LLVMEvents.raiseUB m : MCFGtop X) := by
  simp only [Vellvm.Semantics.LLVMEvents.raiseUB, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis]
  exact .vis _ _ rfl fun y => nomatch y

theorem NFE.eou {X : Type} (r : Vellvm.Semantics.EOU.EOU X) :
    NFE (Vellvm.Semantics.LLVMEvents.EOU_to_itree r : MCFGtop X) := by
  cases r <;>
    first
    | exact .ret _
    | (simp only [Vellvm.Semantics.LLVMEvents.EOU_to_itree, Vellvm.Semantics.LLVMEvents.raise, Vellvm.Semantics.LLVMEvents.raiseOOM, Vellvm.Semantics.LLVMEvents.raiseUB, Vellvm.Utils.ITreeUtil.trigger_cast',
        ITree.trigger, bind_vis]
       exact .vis _ _ rfl fun y => nomatch y)

theorem NFE.map_monad {A B : Type} (f : A → MCFGtop B) :
    (l : List A) → (∀ a ∈ l, NFE (f a)) → NFE (Vellvm.Utils.ListUtil.map_monad f l)
  | [], _ => .ret _
  | a :: l, h => by
    simp only [Vellvm.Utils.ListUtil.map_monad, ITree.bind_eq, ITree.pure_eq]
    exact .bind (h a (List.mem_cons_self ..)) fun _ =>
      .bind (NFE.map_monad f l fun b hb => h b (List.mem_cons_of_mem _ hb)) fun _ => .ret _

theorem NFE.gread (i : raw_id) : NFE (gread i : MCFGtop dvalue) := .vis _ _ rfl fun y => .ret y

theorem NFE.lookup_id (i : ident) : NFE (lookup_id i) := by
  cases i <;> exact .vis _ _ rfl fun y => .ret y

theorem NFE.draw (dt : dtyp) : NFE (draw dt : MCFGtop dvalue) := .vis _ _ rfl fun y => .ret y

theorem NFE.convert (ct : Vellvm.Syntax.LLVMAst.conversion_type) (t1 : dtyp) (v : dvalue) (t2 : dtyp) :
    NFE (Vellvm.Semantics.Operations.Conversion.convert ct t1 v t2) := by
  cases ct <;> simp only [Vellvm.Semantics.Operations.Conversion.convert]
  · split
    · exact .ret _
    · split
      · exact NFE.eou _
      · exact NFE.raise _
  · exact NFE.eou _
  · exact .vis _ _ rfl fun y => .ret y

section Freeze

theorem NFE.fmap_pure {X Y : Type} (f : X → Y) (x : X) : NFE (f <$> (pure x : MCFGtop X)) := by
  first
  | exact .ret _
  | (simp only [Functor.map, ITree.pure_eq]; exact .ret _)
  | (simp; exact .ret _)
open Vellvm.Semantics.Operations.Freeze

theorem NFE.freeze_base (dt : dtyp) (v : dvalue_base) :
    NFE (Vellvm.Semantics.Operations.Freeze.freeze_base dt v : MCFGtop dvalue) := by
  unfold Vellvm.Semantics.Operations.Freeze.freeze_base
  split
  · exact NFE.draw _
  · split
    · exact .bind (NFE.draw _) fun _ => .ret _
    · exact NFE.fmap_pure _ _
  · exact NFE.fmap_pure _ _

mutual
theorem NFE.freeze_h : (dv : dvalue) → (dt : dtyp) → NFE (freeze.freeze_h (E := MCFGEtop) dv dt)
  | .DVALUE_Base v, dt => by rw [freeze.freeze_h]; exact NFE.freeze_base dt v
  | .DVALUE_Struct _ fields, dt => by
    cases dt <;> simp only [freeze.freeze_h] <;>
      first | exact NFE.raise _ | exact .bind (NFE.freeze_fields fields _ []) fun _ => .ret _
  | .DVALUE_Array _ elts, dt => by
    cases dt <;> simp only [freeze.freeze_h] <;>
      first | exact NFE.raise _ | exact .bind (NFE.freeze_elts _ elts []) fun _ => .ret _
theorem NFE.freeze_fields : (dvs : List dvalue) → (dts : List dtyp) → (acc : List dvalue) →
    NFE (freeze.freeze_fields (E := MCFGEtop) dvs dts acc)
  | [], [], acc => by rw [freeze.freeze_fields]; exact .ret _
  | v :: vs, t :: ts, acc => by
    rw [freeze.freeze_fields]
    exact .bind (NFE.freeze_h v t) fun _ => NFE.freeze_fields vs ts _
  | [], _ :: _, acc => by simp only [freeze.freeze_fields]; exact NFE.raise _
  | _ :: _, [], acc => by simp only [freeze.freeze_fields]; exact NFE.raise _
theorem NFE.freeze_elts : (t : dtyp) → (dvs : List dvalue) → (acc : List dvalue) →
    NFE (freeze.freeze_elts (E := MCFGEtop) t dvs acc)
  | t, [], acc => by rw [freeze.freeze_elts]; exact .ret _
  | t, v :: vs, acc => by
    rw [freeze.freeze_elts]
    exact .bind (NFE.freeze_h v t) fun _ => NFE.freeze_elts t vs _
end

theorem NFE.freeze (dt : dtyp) (dv : dvalue) :
    NFE (Vellvm.Semantics.Operations.Freeze.freeze dt dv : MCFGtop dvalue) := by
  rw [Vellvm.Semantics.Operations.Freeze.freeze]; exact NFE.freeze_h dv dt

end Freeze

section Exp

private theorem sizeOf_snd_lt_of_mem {α β : Type} [SizeOf α] [SizeOf β] {x : α × β}
    {l : List (α × β)} (h : x ∈ l) : sizeOf x.2 < sizeOf l := by
  have h1 := List.sizeOf_lt_of_mem h
  have h2 : sizeOf x.2 < sizeOf x := by cases x; simp_wf; omega
  omega

/-- Every expression's denotation is free of stack push and pop events. -/
theorem NFE.denote_exp (top : Option dtyp) (o : exp dtyp) : NFE (denote_exp top o) := by
  cases o with
  | EXP_Ident i => rw [Vellvm.Semantics.Denotation.denote_exp]; exact NFE.lookup_id i
  | EXP_BlockAddress f b => rw [Vellvm.Semantics.Denotation.denote_exp]; exact NFE.gread _
  | EXP_Integer x => cases top <;> rw [Vellvm.Semantics.Denotation.denote_exp] <;> first | exact NFE.raise _ | exact NFE.eou _
  | EXP_Float x => cases top <;> rw [Vellvm.Semantics.Denotation.denote_exp] <;> first | exact NFE.raise _ | exact NFE.eou _
  | EXP_Bool b => cases b <;> rw [Vellvm.Semantics.Denotation.denote_exp] <;> exact .ret _
  | EXP_Null => rw [Vellvm.Semantics.Denotation.denote_exp]; exact .ret _
  | EXP_Zero_initializer => cases top <;> rw [Vellvm.Semantics.Denotation.denote_exp] <;> first | exact NFE.raise _ | exact NFE.eou _
  | EXP_Cstring es =>
    rw [Vellvm.Semantics.Denotation.denote_exp]
    exact .bind (NFE.map_monad _ es fun te _ => NFE.denote_exp _ te.2) fun _ => .ret _
  | EXP_Undef => cases top <;> rw [Vellvm.Semantics.Denotation.denote_exp] <;> exact .ret _
  | EXP_Poison => cases top <;> rw [Vellvm.Semantics.Denotation.denote_exp] <;> exact .ret _
  | EXP_Struct es =>
    rw [Vellvm.Semantics.Denotation.denote_exp]
    exact .bind (NFE.map_monad _ es fun te _ => NFE.denote_exp _ te.2) fun _ => .ret _
  | EXP_Packed_struct es =>
    rw [Vellvm.Semantics.Denotation.denote_exp]
    exact .bind (NFE.eou _) fun _ =>
      .bind (NFE.map_monad _ es fun te _ => NFE.denote_exp _ te.2) fun _ => .ret _
  | EXP_Array es =>
    rw [Vellvm.Semantics.Denotation.denote_exp]
    exact .bind (NFE.map_monad _ es fun te _ => NFE.denote_exp _ te.2) fun _ => .ret _
  | EXP_Vector es =>
    rw [Vellvm.Semantics.Denotation.denote_exp]
    exact .bind (NFE.map_monad _ es fun te _ => NFE.denote_exp _ te.2) fun _ => .ret _
  | OP_IBinop iop dt op1 op2 =>
    rw [Vellvm.Semantics.Denotation.denote_exp]
    exact .bind (NFE.denote_exp _ op1) fun _ => .bind (NFE.denote_exp _ op2) fun _ => NFE.eou _
  | OP_ICmp ss cmp dt op1 op2 =>
    rw [Vellvm.Semantics.Denotation.denote_exp]
    exact .bind (NFE.denote_exp _ op1) fun _ => .bind (NFE.denote_exp _ op2) fun _ => NFE.eou _
  | OP_FBinop fop fm dt op1 op2 =>
    rw [Vellvm.Semantics.Denotation.denote_exp]
    exact .bind (NFE.denote_exp _ op1) fun _ => .bind (NFE.denote_exp _ op2) fun _ => NFE.eou _
  | OP_Fneg fm p =>
    obtain ⟨dt, op⟩ := p
    rw [Vellvm.Semantics.Denotation.denote_exp]
    exact .bind (NFE.denote_exp _ op) fun _ => NFE.eou _
  | OP_FCmp fcmp fm dt op1 op2 =>
    rw [Vellvm.Semantics.Denotation.denote_exp]
    exact .bind (NFE.denote_exp _ op1) fun _ => .bind (NFE.denote_exp _ op2) fun _ => NFE.eou _
  | OP_Conversion ct dt1 op dt2 =>
    rw [Vellvm.Semantics.Denotation.denote_exp]
    exact .bind (NFE.denote_exp _ op) fun _ => NFE.convert _ _ _ _
  | OP_GetElementPtr fl dt1 p idxs =>
    obtain ⟨dt2, pv⟩ := p
    rw [Vellvm.Semantics.Denotation.denote_exp]
    exact .bind (NFE.denote_exp _ pv) fun _ =>
      .bind (NFE.map_monad _ idxs fun te _ => NFE.denote_exp _ te.2) fun _ => NFE.eou _
  | OP_ExtractElement p1 p2 =>
    obtain ⟨d1, e1⟩ := p1; obtain ⟨d2, e2⟩ := p2
    rw [Vellvm.Semantics.Denotation.denote_exp]
    exact .bind (NFE.denote_exp _ e1) fun _ => .bind (NFE.denote_exp _ e2) fun _ => NFE.eou _
  | OP_InsertElement p1 p2 p3 =>
    obtain ⟨d1, e1⟩ := p1; obtain ⟨d2, e2⟩ := p2; obtain ⟨d3, e3⟩ := p3
    rw [Vellvm.Semantics.Denotation.denote_exp]
    exact .bind (NFE.denote_exp _ e1) fun _ =>
      .bind (.bind (NFE.denote_exp _ e2) fun _ => NFE.eou _) fun _ =>
        .bind (NFE.denote_exp _ e3) fun _ => NFE.eou _
  | OP_ShuffleVector p1 p2 p3 =>
    obtain ⟨d1, e1⟩ := p1; obtain ⟨d2, e2⟩ := p2; obtain ⟨d3, e3⟩ := p3
    rw [Vellvm.Semantics.Denotation.denote_exp]
    exact .bind (NFE.denote_exp _ e1) fun _ =>
      .bind (NFE.denote_exp _ e2) fun _ => .bind (NFE.denote_exp _ e3) fun _ => NFE.eou _
  | OP_ExtractValue p1 idxs =>
    obtain ⟨d1, e1⟩ := p1
    rw [Vellvm.Semantics.Denotation.denote_exp]
    exact .bind (NFE.denote_exp _ e1) fun _ => NFE.eou _
  | OP_InsertValue p1 p2 idxs =>
    obtain ⟨d1, e1⟩ := p1; obtain ⟨d2, e2⟩ := p2
    rw [Vellvm.Semantics.Denotation.denote_exp]
    exact .bind (NFE.denote_exp _ e1) fun _ => .bind (NFE.denote_exp _ e2) fun _ => NFE.eou _
  | OP_Select fm p1 p2 p3 =>
    obtain ⟨d1, e1⟩ := p1; obtain ⟨d2, e2⟩ := p2; obtain ⟨d3, e3⟩ := p3
    rw [Vellvm.Semantics.Denotation.denote_exp]
    exact .bind (NFE.denote_exp _ e1) fun _ =>
      .bind (NFE.denote_exp _ e2) fun _ => .bind (NFE.denote_exp _ e3) fun _ => NFE.eou _
  | EXP_Metadata md =>
    cases md with
    | METADATA_Const p =>
      obtain ⟨d1, e1⟩ := p
      rw [Vellvm.Semantics.Denotation.denote_exp]
      exact NFE.denote_exp _ e1
    | _ => rw [Vellvm.Semantics.Denotation.denote_exp] <;> exact .ret _
  | EXP_Asm => rw [Vellvm.Semantics.Denotation.denote_exp]; exact NFE.raise _
  | EXP_Splat p =>
    obtain ⟨d1, e1⟩ := p
    rw [Vellvm.Semantics.Denotation.denote_exp]
    exact .bind (NFE.eou _) fun szt => .bind (NFE.denote_exp _ e1) fun _ => .ret _
  | OP_Freeze p =>
    obtain ⟨d1, e1⟩ := p
    rw [Vellvm.Semantics.Denotation.denote_exp]
    exact .bind (NFE.denote_exp _ e1) fun _ => NFE.freeze _ _
termination_by sizeOf o
decreasing_by
  all_goals
    simp_wf <;> first
      | omega
      | (have := sizeOf_snd_lt_of_mem ‹_ ∈ _›; omega)

end Exp

section Term

theorem NF.denote_exp' (top : Option dtyp) (o : exp dtyp) : NF (denote_exp' top o) :=
  NF.withCall (NFE.denote_exp top o)

theorem NF.raise {X : Type} (m : string) : NF (Vellvm.Semantics.LLVMEvents.raise m : CFGtop X) := by
  simp only [Vellvm.Semantics.LLVMEvents.raise, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis]
  exact NF.ev _ rfl _ fun y => nomatch y

theorem NF.raiseUB {X : Type} (m : string) : NF (Vellvm.Semantics.LLVMEvents.raiseUB m : CFGtop X) := by
  simp only [Vellvm.Semantics.LLVMEvents.raiseUB, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis]
  exact NF.ev _ rfl _ fun y => nomatch y

theorem NF.eou {X : Type} (r : Vellvm.Semantics.EOU.EOU X) :
    NF (Vellvm.Semantics.LLVMEvents.EOU_to_itree r : CFGtop X) := by
  cases r <;>
    first
    | exact .ret _
    | (simp only [Vellvm.Semantics.LLVMEvents.EOU_to_itree, Vellvm.Semantics.LLVMEvents.raise, Vellvm.Semantics.LLVMEvents.raiseOOM, Vellvm.Semantics.LLVMEvents.raiseUB, Vellvm.Utils.ITreeUtil.trigger_cast',
        ITree.trigger, bind_vis]
       exact NF.ev _ rfl _ fun y => nomatch y)

theorem NF.map_monad {A B : Type} (f : A → CFGtop B) :
    (l : List A) → (∀ a ∈ l, NF (f a)) → NF (Vellvm.Utils.ListUtil.map_monad f l)
  | [], _ => .ret _
  | a :: l, h => by
    simp only [Vellvm.Utils.ListUtil.map_monad, ITree.bind_eq, ITree.pure_eq]
    exact .bind (h a (List.mem_cons_self ..)) fun _ =>
      .bind (NF.map_monad f l fun b hb => h b (List.mem_cons_of_mem _ hb)) fun _ => .ret _

/-- **Every non-`invoke` terminator denotes an `NF` tree.** -/
theorem NF.denote_terminator (t : (instr_id × terminator dtyp) × List (metadata dtyp))
    (ht : ∀ a b c d e f, t.1.2 ≠ TERM_Invoke a b c d e f) : NF (denote_terminator t) := by
  obtain ⟨⟨iid, tm⟩, md⟩ := t
  cases tm with
  | TERM_Ret p =>
    obtain ⟨dt, op⟩ := p
    simp only [Vellvm.Semantics.Denotation.denote_terminator]
    exact .bind (NF.denote_exp' _ _) fun _ => .ret _
  | TERM_Ret_void => simp only [Vellvm.Semantics.Denotation.denote_terminator]; exact .ret _
  | TERM_Br p b1 b2 =>
    obtain ⟨dt, op⟩ := p
    simp only [Vellvm.Semantics.Denotation.denote_terminator]
    refine .bind (NF.denote_exp' _ _) fun v => ?_
    split
    · split <;> exact .ret _
    · exact NF.raiseUB _
    · exact NF.raise _
  | TERM_Br_1 b => simp only [Vellvm.Semantics.Denotation.denote_terminator]; exact .ret _
  | TERM_Switch p db ds =>
    obtain ⟨dt, e⟩ := p
    simp only [Vellvm.Semantics.Denotation.denote_terminator]
    refine .bind (NF.denote_exp' _ _) fun v => ?_
    split
    · exact NF.raiseUB _
    · exact .bind (NF.eou _) fun _ => .ret _
  | TERM_Unreachable => simp only [Vellvm.Semantics.Denotation.denote_terminator]; exact NF.raiseUB _
  | TERM_Invoke a b c d e f => exact absurd rfl (ht a b c d e f)
  | TERM_Resume p =>
    obtain ⟨dt, e⟩ := p
    simp only [Vellvm.Semantics.Denotation.denote_terminator]
    refine .bind (NF.denote_exp' _ _) fun v => ?_
    simp only [Vellvm.Semantics.LLVMEvents.raiseLLVM, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis]
    exact NF.ev _ rfl _ fun y => nomatch y
  | TERM_IndirectBr p brs fn =>
    obtain ⟨dt, e⟩ := p
    simp only [Vellvm.Semantics.Denotation.denote_terminator]
    refine .bind (NF.denote_exp' _ _) fun v => ?_
    split
    · exact NF.raiseUB _
    · split
      · exact NF.raise _
      · refine .bind (NF.map_monad _ brs fun b _ =>
          .bind (NF.ev _ rfl _ fun y => .ret y) fun _ => .ret _) fun _ => ?_
        split
        · exact NF.raise _
        · split
          · exact .ret _
          · exact NF.raiseUB _

end Term

end Equiv.Whole.PrefixLockLocalsExp
