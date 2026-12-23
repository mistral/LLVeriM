import Equiv.Whole.GlueF4
import Equiv.Whole.PrefixLockLocalsTree
import Equiv.Whole.PrefixLockLocalsExp
import Equiv.Whole.PrefixLockLocalsPhis
import Equiv.Whole.PrefixLockLibCallIo

/-!
# Layer 4: one step keeps the locals stack's tail (`frame_main`'s locals)

`PrefixLockRetSpec.frame_main` carries, along a frame run at depth `D`, that the tail
`s.2.1.2` of the locals stack (the callers' local frames) is unchanged; at the callee's `ret` this
is `GlueF1.callee_spec`'s `RetFrame` second conjunct. A nested call restores it by `retSt` and
`CallSide`'s `kV` conjunct. The other steps keep it by the
one-step lemmas of this file: a non-call instruction, an intrinsic (`LibCallStep.intr`), a
terminator, a block's `φ`s and a `puts`/`putchar` call (`LibCallStep.io`) change at most the
current local frame `s.2.1.1`.

`runsTo_instr_locals` is proved through
`PrefixLockLocalsTree.vrun_tail` (every event of a non-call instruction's denotation keeps the
tail).
-/

namespace Equiv.Whole.PrefixLockLocalsStep

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
open Equiv.Whole.RunHypF3 (FTab VPos VInstrT VTermT RunsTo isCall)
open Equiv.Whole.GlueF4 (LibCallStep NoIntrHead LibHeadOK LibTable libIntr?)

set_option autoImplicit false

section IntrNF
open Equiv.Whole.PrefixLockLocalsTree Equiv.Whole.PrefixLockLocalsExp Vellvm.Semantics.Attributes

/-! The parts of an intrinsic call's denotation (`denote_instr`'s `INSTR_Call` case with
`intrinsic_exp f = some _`) are `NF` trees: no stack push or pop. -/

theorem NF.assert_deref (b : Bool) (n : _) (v : dvalue) (m : string) :
    NF (assert_dereferenceable (E := CFGEtop) b n v m) := by
  unfold assert_dereferenceable
  split
  · split
    · exact .ret _
    · simp only [load, ITree.bind_eq, ITree.pure_eq]
      exact .bind (NF.ev _ rfl _ fun y => .ret y) fun _ => .ret _
  · exact NF.raiseUB _
  · exact NF.raise _

theorem NF.apply_attrs (attrs : List param_attr) (m : string) (dt : dtyp) (v : dvalue) :
    NF (apply_attrs (E := CFGEtop) attrs m dt v) := by
  simp only [Vellvm.Semantics.Attributes.apply_attrs, ITree.bind_eq, ITree.pure_eq]
  refine .bind (NF.eou _) fun v => .bind ?_ fun _ => .ret _
  unfold assert_attrs_dereferenceable
  split
  · exact NF.assert_deref _ _ _ _
  · exact .ret _


theorem NF.denote_call_args (args : List (texp dtyp × List param_attr)) (m : string) :
    NF (denote_call_args args m) :=
  NF.map_monad _ args fun a _ => by
    obtain ⟨⟨t, op⟩, attrs⟩ := a
    exact .bind (NF.denote_exp' _ _) fun v => .bind (NF.apply_attrs _ _ _ _) fun _ => .ret _

theorem NF.assume_checks (c : assume_bundle_check CFGEtop) (hc : c ∈ (assume_bundle_checks (E := CFGEtop)).map Prod.snd)
    (loc : string) (vs : List dvalue) : NF (c loc vs) := by
  simp only [assume_bundle_checks, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl <;>
    simp only [assume_nonnull, assume_noundef, assume_align, assume_dereferenceable,
      assume_violated, assume_malformed] <;>
    repeat' (first
      | exact .ret _
      | exact NF.raiseUB _
      | exact NF.raise _
      | exact NF.assert_deref _ _ _ _
      | split)

theorem bundle_check_mem {f : exp dtyp} {tag : string} {c : assume_bundle_check CFGEtop}
    (h : bundle_check (E := CFGEtop) f tag = some c) :
    c ∈ (assume_bundle_checks (E := CFGEtop)).map Prod.snd := by
  unfold bundle_check at h
  split at h
  · revert h
    cases hx : List.find? (fun x => string.eqb x.fst tag) (assume_bundle_checks (E := CFGEtop)) with
    | none => intro h; cases h
    | some x =>
      intro h; cases h
      exact List.mem_map.2 ⟨x, List.mem_of_find?_eq_some hx, rfl⟩
  · cases h

theorem NF.denote_operand_bundles (loc : string) (f : exp dtyp) (obs : List (operand_bundle dtyp)) :
    NF (denote_operand_bundles loc f obs) := by
  unfold Vellvm.Semantics.Denotation.denote_operand_bundles
  refine .bind (NF.map_monad _ obs fun ob _ => ?_) fun _ => .ret _
  refine .bind (NF.map_monad _ _ fun o _ => ?_) fun vs => ?_
  · cases o with
    | SSA_value p => exact NF.denote_exp' _ _
    | Metadata_string _ => exact .ret _
  · split
    · rename_i c hc; exact NF.assume_checks c (bundle_check_mem hc) _ _
    · exact .ret _

theorem NF.check_call_return (fa : List fn_attr) (ra : List param_attr) (rg : Option (List (int_syntax × int_syntax)))
    (loc : string) (t : dtyp) (args : List dvalue) (res : exc ⊕ dvalue) :
    NF (check_call_return (E := CFGEtop) fa ra rg loc t args res) := by
  unfold Vellvm.Semantics.Attributes.check_call_return
  simp only [ITree.bind_eq, ITree.pure_eq]
  refine .bind (NF.eou _) fun _ => ?_
  split
  · exact .ret _
  · exact .bind (NF.apply_attrs _ _ _ _) fun _ => .ret _

theorem NF.intr_instr {i : VInstrT} {va : Option ptr} {n : string}
    (hi : Equiv.Whole.GlueF4.libIntr? i = some n) : NF (denote_instr i va) := by
  obtain ⟨⟨pt, ins⟩, md⟩ := i
  cases ins <;> simp only [Equiv.Whole.GlueF4.libIntr?, reduceCtorEq] at hi
  rename_i fn args anns obs
  obtain ⟨dt, f⟩ := fn
  simp only [denote_instr, hi, ITree.bind_eq, ITree.pure_eq]
  refine .bind (NF.denote_call_args _ _) fun vs => .bind (NF.denote_operand_bundles _ _ _) fun _ => ?_
  refine .bind (NF.ev _ rfl _ fun y => .ret y) fun res => ?_
  refine .bind (NF.check_call_return _ _ _ _ _ _ _) fun res => ?_
  cases res with
  | inl e =>
    simp only [raiseLLVM, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis]
    exact NF.ev _ rfl _ fun y => nomatch y
  | inr v =>
    simp only [bind_ret_l]
    cases pt with
    | IVoid _ => exact .ret _
    | IId id => exact NF.ev _ rfl _ fun y => .ret y

end IntrNF

section InstrNF
open Equiv.Whole.PrefixLockLocalsTree Equiv.Whole.PrefixLockLocalsExp Vellvm.Semantics.Attributes

/-! A non-call instruction's denotation is an `NF` tree, reusing
`PrefixLockLocalsExp`'s `NF.denote_exp'`/`NF.map_monad` and the `IntrNF` lemmas above. -/

theorem NF.raiseLLVM {X : Type} (x : exc) : NF (Vellvm.Semantics.LLVMEvents.raiseLLVM x : CFGtop X) := by
  simp only [Vellvm.Semantics.LLVMEvents.raiseLLVM, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis]
  exact NF.ev _ rfl _ fun y => nomatch y

/-- Splitting tactic for `NF` goals. -/
macro "nf_tac" : tactic => `(tactic| repeat (first
    | assumption
    | exact NF.ret _
    | exact NF.eou _
    | exact NF.raise _
    | exact NF.raiseUB _
    | exact NF.raiseLLVM _
    | exact NF.denote_exp' _ _
    | exact NF.ev _ rfl _ fun y => .ret _
    | (apply NF.map_monad; intro _ _)
    | (intro _)
    | (apply NF.bind)
    | split))

theorem NF.loadDeref (md : List (metadata dtyp)) (v : dvalue) (m : string) :
    NF (assert_load_dereferenceable (E := CFGEtop) md v m) := by
  unfold assert_load_dereferenceable
  split
  · exact NF.assert_deref _ _ _ _
  · exact .ret _

/-- A non-call instruction's denotation has only tail-keeping events. -/
theorem NF.instr (i : (instr_id × instr dtyp) × List (metadata dtyp)) (va : Option ptr)
    (hi : Equiv.Whole.RunHypF3.isCall i = false) : NF (denote_instr i va) := by
  obtain ⟨⟨id, ins⟩, md⟩ := i
  cases ins <;> simp only [Equiv.Whole.RunHypF3.isCall, Bool.true_eq_false] at hi <;>
    cases id <;> simp only [denote_instr, denote_cmpxchg, denote_atomicrmw, Vellvm.Semantics.LLVMEvents.lwrite,
      Vellvm.Semantics.LLVMEvents.alloca, Vellvm.Semantics.LLVMEvents.load, Vellvm.Semantics.LLVMEvents.store,
      Vellvm.Semantics.LLVMEvents.stack_get_exc, ITree.trigger, ITree.bind_eq, ITree.pure_eq]
  all_goals nf_tac
  all_goals first
    | exact NF.loadDeref _ _ _
    | (unfold denote_atomic_rmw_operation; nf_tac)
    | skip
  all_goals nf_tac

end InstrNF

/-- A non-call instruction (`VStep.instr`) keeps the locals stack's tail. -/
theorem runsTo_instr_locals {F : FTab} {i : VInstrT} {va : Option ptr} {s s' : FusedS}
    (hi : isCall i = false) (h : RunsTo F (denote_instr i va) s () s') :
    s'.2.1.2 = s.2.1.2 :=
  Equiv.Whole.PrefixLockLocalsTree.vrun_tail _ (NF.instr i va hi) _ _ _ (Equiv.Whole.RunHypF3Reach.RunsTo.vrun h)

/-- An intrinsic call (`LibCallStep.intr`: `malloc`, `free`, `llvm.mem*`) keeps the locals stack's
tail. -/
theorem runsTo_intr_locals {F : FTab} {i : VInstrT} {va : Option ptr} {s s' : FusedS} {n : string}
    (hi : libIntr? i = some n) (h : RunsTo F (denote_instr i va) s () s') :
    s'.2.1.2 = s.2.1.2 :=
  Equiv.Whole.PrefixLockLocalsTree.vrun_tail (mcfg_ctx F) (NF.intr_instr (va := va) hi) s s' ()
    (Equiv.Whole.RunHypF3Reach.RunsTo.vrun h)

/-- `t` is an `invoke` terminator (which runs a call, so its callee pushes and pops a local frame).
F4's lowered terminators are never `invoke`. -/
def isInvoke (t : VTermT) : Bool :=
  match t.1.2 with
  | TERM_Invoke _ _ _ _ _ _ => true
  | _ => false

/-- A non-`invoke` terminator (`VStep.jump`'s and `VStep.ret`'s first run) keeps the locals stack's
tail, whatever it returns. -/
theorem runsTo_term_locals {F : FTab} {t : VTermT} {s s' : FusedS} {r : block_id ⊕ dvalue}
    (ht : isInvoke t = false) (h : RunsTo F (denote_terminator t) s r s') : s'.2.1.2 = s.2.1.2 := by
  have hNF : Equiv.Whole.PrefixLockLocalsTree.NF (denote_terminator t) :=
    Equiv.Whole.PrefixLockLocalsExp.NF.denote_terminator t fun a b c d e f he => by
      obtain ⟨⟨_, tm⟩, _⟩ := t
      cases he; simp [isInvoke] at ht
  exact Equiv.Whole.PrefixLockLocalsTree.vrun_tail (mcfg_ctx F) hNF s s' r
    (Equiv.Whole.RunHypF3Reach.RunsTo.vrun h)

/-- A block's `φ`s (`VStep.jump`'s second run) keep the locals stack's tail. -/
theorem runsTo_phis_locals {F : FTab} {bid : block_id}
    {phis : List ((local_id × phi dtyp) × List (metadata dtyp))} {s s' : FusedS}
    (h : RunsTo F (denote_phis bid phis) s () s') : s'.2.1.2 = s.2.1.2 :=
  Equiv.Whole.PrefixLockLocalsTree.vrun_tail _ (Equiv.Whole.PrefixLockLocalsPhis.NF.denote_phis bid phis)
    s s' () (Equiv.Whole.RunHypF3Reach.RunsTo.vrun h)

/-- A `libIO?` head is a direct call of a declared global `@puts`/`@putchar`. -/
theorem libIO?_inv {q : mcfg dtyp} {i : VInstrT} (h : Equiv.Whole.GlueF4.libIO? q i = true) :
    ∃ pt n dt args anns obs md,
      i = ((pt, INSTR_Call (dt, EXP_Ident (ID_Global (Name n))) args anns obs), md) ∧
      (string.eqb n (string.ofString "puts") || string.eqb n (string.ofString "putchar")) = true ∧
      q.m_declarations.any (fun d => decide (dc_name d = Name n)) = true := by
  obtain ⟨⟨pt, ins⟩, md⟩ := i
  unfold Equiv.Whole.GlueF4.libIO? at h
  split at h
  · rename_i dt n args anns obs heq
    simp only at heq; subst heq
    simp only [Bool.and_eq_true] at h
    exact ⟨pt, n, dt, args, anns, obs, md, rfl, h.1, h.2⟩
  · cases h

/-- `ascii.eqb` is equality (copy of `WalkLibF4.ascii_eqb_true'`, which this file does not import). -/
theorem ascii_eqb_true {a b : ascii} (h : ascii.eqb a b = true) : a = b := by
  cases a; cases b
  simp only [ascii.eqb, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  subst h0 h1 h2 h3 h4 h5 h6 h7; rfl

/-- `string.eqb` is equality (copy of `WalkLibF4.string_eqb_true'`). -/
theorem string_eqb_true : ∀ {a b : string}, string.eqb a b = true → a = b
  | .EmptyString, .EmptyString, _ => rfl
  | .String c s, .String c' s', h => by
    simp only [string.eqb, Bool.and_eq_true] at h
    rw [ascii_eqb_true h.1, string_eqb_true h.2]
  | .EmptyString, .String _ _, h => by simp [string.eqb] at h
  | .String _ _, .EmptyString, h => by simp [string.eqb] at h

/-- A declared `puts`/`putchar` is bound, in a `LibTable` global environment, to an address whose
table entry is that library function's denotation. -/
theorem libTable_lib {q : mcfg dtyp} {F : FTab} {g : rmap dvalue} {n : string} (hL : LibTable q F g)
    (hpn : (n.eqb (string.ofString "puts") || n.eqb (string.ofString "putchar")) = true)
    (hdecl : (q.m_declarations.any fun d => decide (d.dc_name = Name n)) = true) :
    ∃ fv ld, RM.find (Name n) g = some fv ∧ lookup_defn fv F = some ld ∧
      (ld = Vellvm.Semantics.Libraries.puts_denotation ∨ ld = Vellvm.Semantics.Libraries.putchar_denotation) := by
  obtain ⟨d, hd, hde⟩ := List.any_eq_true.1 hdecl
  have hdn : d.dc_name = Name n := of_decide_eq_true hde
  rcases Bool.or_eq_true _ _ ▸ hpn with h | h
  · obtain rfl := string_eqb_true h
    have hmem : (Name (string.ofString "puts"), Vellvm.Semantics.Libraries.puts_denotation) ∈
        Vellvm.Semantics.Libraries.library_functions q.m_declarations := by
      unfold Vellvm.Semantics.Libraries.library_functions
      refine List.mem_filter.2 ⟨?_, ?_⟩
      · exact List.mem_cons.2 (.inl (Prod.ext (by decide +kernel) rfl))
      · refine List.any_eq_true.2 ⟨_, List.mem_map_of_mem hd, ?_⟩
        simp only [decide_eq_true_eq]; exact hdn
    obtain ⟨fv, h1, h2⟩ := hL _ hmem
    exact ⟨fv, _, h1, h2, .inl rfl⟩
  · obtain rfl := string_eqb_true h
    have hmem : (Name (string.ofString "putchar"), Vellvm.Semantics.Libraries.putchar_denotation) ∈
        Vellvm.Semantics.Libraries.library_functions q.m_declarations := by
      unfold Vellvm.Semantics.Libraries.library_functions
      refine List.mem_filter.2 ⟨?_, ?_⟩
      · exact List.mem_cons_of_mem _ (List.mem_singleton.2 (Prod.ext (by decide +kernel) rfl))
      · refine List.any_eq_true.2 ⟨_, List.mem_map_of_mem hd, ?_⟩
        simp only [decide_eq_true_eq]; exact hdn
    obtain ⟨fv, h1, h2⟩ := hL _ hmem
    exact ⟨fv, _, h1, h2, .inr rfl⟩

/-- A `puts`/`putchar` call (`LibCallStep.io`; `NoIntrHead` excludes the `intr` alternative)
keeps the locals stack's tail. `LibHeadOK` (`VStep4`'s guard) makes the head a `libIO?` call of
`q`, and `LibTable` (`PinF4`'s, carried by `VStep4`'s global environment) binds its callee to the
library's denotation in `F`. -/
theorem libCallStep_io_locals {q : mcfg dtyp} {F : FTab} {x y : VPos} (h : LibCallStep F x y)
    (hn : NoIntrHead x) (hH : LibHeadOK q x) (hL : LibTable q F x.st.2.2) :
    y.st.2.1.2 = x.st.2.1.2 := by
  cases h with
  | intr fr i c cs s s' log log' n hc hi _ _ =>
    have := hn i c hc; rw [hi] at this; cases this
  | io fr i c cs s s1 s' log dt cc fv args kV ld bs hc hrun hni hlk hld =>
    show s'.2.1.2 = s.2.1.2
    obtain ⟨h1, k', h2, h3⟩ := hrun (Equiv.Sim.VInstr.VRunner (mcfg_ctx F) Unit) rfl
      (Equiv.Sim.VInstr.libCallLaw_VRunner _ _) Ret
    simp only [Equiv.Sim.VInstr.VRunner, Equiv.Sim.VInstr.VRun_ret, bind_ret_r] at h1 h2 h3
    have hO := Equiv.Whole.GlueF4.OutTo.pre (h1.trans h2) (.out (Equiv.Whole.GlueF4.OutTo.of_TauTo h3))
    have hio := hH i c hc hni
    obtain ⟨pt, n, dt0, cargs, anns, obs, md, rfl, hpn, hdecl⟩ := libIO?_inv hio
    have hie : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp
        (EXP_Ident (ID_Global (Name n)) : exp dtyp) = none := hni
    simp only [denote_instr, hie, Equiv.Sim.Call.denote_exp'_global, Equiv.Sim.Call.call_eq,
      ITree.bind_eq, ITree.pure_eq] at hO
    have hGs := libTable_lib hL hpn hdecl
    refine Equiv.Whole.PrefixLockLibCallIo.TailIn.bind_nf (ctx := mcfg_ctx F)
      (G := fun g => ∃ fv ld, RM.find (Name n) g = some fv ∧ lookup_defn fv F = some ld ∧
        (ld = Vellvm.Semantics.Libraries.puts_denotation ∨ ld = Vellvm.Semantics.Libraries.putchar_denotation))
      (NF.denote_call_args _ _) (fun vs => ?_) s s' () _ hGs hO
    refine Equiv.Whole.PrefixLockLibCallIo.TailIn.bind_nf (NF.denote_operand_bundles _ _ _) fun _ => ?_
    refine Equiv.Whole.PrefixLockLibCallIo.TailIn.lib_call _ _ _ _ (fun r => ?_) (fun g hg => hg)
    refine Equiv.Whole.PrefixLockLibCallIo.TailO.of_NF _
      (Equiv.Whole.PrefixLockLocalsTree.NF.bind (NF.check_call_return _ _ _ _ _ _ _) fun res => ?_)
    cases res with
    | inl e =>
      refine Equiv.Whole.PrefixLockLocalsTree.NF.bind (NF.raiseLLVM _) fun _ => ?_
      cases pt with
      | IVoid _ => exact .ret _
      | IId id => exact Equiv.Whole.PrefixLockLocalsTree.NF.ev _ rfl _ fun y => .ret y
    | inr v =>
      simp only [bind_ret_l]
      cases pt with
      | IVoid _ => exact .ret _
      | IId id => exact Equiv.Whole.PrefixLockLocalsTree.NF.ev _ rfl _ fun y => .ret y

end Equiv.Whole.PrefixLockLocalsStep
