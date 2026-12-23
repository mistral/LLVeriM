import Equiv.Whole.InF5Facts
import Equiv.Sim.OpdF5
import Equiv.Ops.MemIntrStepExamples

/-!
# A library-intrinsic call's run at F5

`libIntr_run_inv5` is `RelF4.libIntr_run_inv` (WalkLibF4) with the fragment premise
`hD : f4frD? fr q` replaced by `hD : f5frD? fr q`. Premises and conclusion are otherwise F4's,
verbatim: a `malloc`, `free` or memory-intrinsic call that Vellvm runs to `s'` is
`call @n(args)` with no operand bundles, its arguments evaluate in `s` without changing it, the
intrinsic handler returns a value `v` (never an exception), and `s'` writes `v` to the call's
local.

F4's proof goes through unchanged, except for the fragment reads:
- the call is taken from `InF5Facts.instrOkD5_of_f5frD`, which gives `callOkD5`. Its conjuncts
  are in the same positions as `callOkD4`'s;
- the arguments are `tatomD5` atoms, so `callArgs_run5` (F4's `callArgs_run`) rests on
  `KeepS.atom5`/`atom5L` (F4's `KeepS.atom4`/`atom4L` plus the `float`/`double` literal arm,
  `OpdF5.denote_exp'_float`, a pure `EOU` computation);
- the declaration facts come from `InF5Facts.intr_declared5` and `InF5Facts.f5frD?_declOk`.

Consumer: `WalkLibLocalsF5.localsInLogG_lib5`.

Rule 6: the statement is F4's but for `hD`. Instance of `hD`: `f5frD_memset`, F4's `memset.ll`
(a `llvm.memset` call) is in `f5frD? false`. The new premise of `callArgs_run5`, on its own.
Instance: `dblMem_args5`, the argument list of `dblMemV`'s
`call double @f(double 2.0)` passes `callArgs_run5`'s premise. Mutation: `dblMem_args_not4`,
F4's premise (`tatomD4`) rejects it, so `callArgs_run5` covers arguments `callArgs_run` does not.
Mutation: `fp80_arg_not5`, an `x86_fp80` literal is not an F5 argument.
-/

namespace Equiv.Whole.LibIntrInvF5

open Equiv.Bridge (PtrMap TyRel ValRel MemMap PtrRel)
open Equiv.Corr (CorrWith FuncRel FnWit VDef VBlock InF4D InF4L codeSlots slotOf CodeRel InstRel
  ExpInstRel)
open Equiv.Ops (MemInv PtrFragCanon)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue Equiv.Whole.GlueF1
open Equiv.Whole.RelF4.LibInv
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

section Atoms
open Vellvm.Semantics.EOU Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Intrinsics
set_option linter.unusedSimpArgs false

open Equiv.Sim.InstrF2 in
mutual
/-- **An F5 atom keeps Vellvm's state** (`RelF4.LibInv.KeepS.atom4` at `atomD5`): F4's arms, plus
the `float`/`double` literal, a pure `EOU` computation. -/
theorem KeepS.atom5 (ctx : CallE ~> CFGtop) (gl : List global_id) (dt : dtyp) (e : exp dtyp)
    (h : Equiv.Corr.atomD5 gl e = true) : KeepS ctx (denote_exp' (some dt) e) := by
  cases e with
  | EXP_Ident i =>
    cases i with
    | ID_Global g => rw [Equiv.Sim.Call.denote_exp'_global]; exact KeepS.gread ctx g
    | ID_Local x => rw [denote_exp'_local]; exact KeepS.lread ctx x
  | EXP_Integer n => rw [denote_exp'_int]; exact KeepS.eou ctx _
  | EXP_Float f => rw [Equiv.Sim.OpdF5.denote_exp'_float]; exact KeepS.eou ctx _
  | EXP_Bool b => cases b
                  · rw [denote_exp'_false]; exact KeepS.ret ctx _
                  · rw [denote_exp'_true]; exact KeepS.ret ctx _
  | EXP_Null => rw [Equiv.Sim.InstrF3.denote_exp'_null]; exact KeepS.ret ctx _
  | EXP_Zero_initializer => rw [denote_exp'_zero]; exact KeepS.eou ctx _
  | EXP_Undef => rw [denote_exp'_undef]; exact KeepS.ret ctx _
  | EXP_Poison => rw [denote_exp'_poison]; exact KeepS.ret ctx _
  | EXP_Struct es =>
    rw [denote_exp'_struct]
    exact KeepS.bind (KeepS.atom5L ctx gl es (by simpa [Equiv.Corr.atomD5] using h)) fun _ => KeepS.ret ctx _
  | EXP_Array es =>
    rw [denote_exp'_array]
    exact KeepS.bind (KeepS.atom5L ctx gl es (by simpa [Equiv.Corr.atomD5] using h)) fun _ => KeepS.ret ctx _
  | EXP_Vector es =>
    rw [denote_exp'_vector]
    exact KeepS.bind (KeepS.atom5L ctx gl es (by simpa [Equiv.Corr.atomD5] using h)) fun _ => KeepS.ret ctx _
  | EXP_Cstring es =>
    rw [denote_exp'_cstring]
    exact KeepS.bind (KeepS.atom5L ctx gl es (by simpa [Equiv.Corr.atomD5] using h)) fun _ => KeepS.ret ctx _
  | _ => simp [Equiv.Corr.atomD5, Equiv.Corr.atomD] at h
/-- `KeepS.atom5` over a list (`KeepS.atom4L` at `atomD5L`). -/
theorem KeepS.atom5L (ctx : CallE ~> CFGtop) (gl : List global_id) (es : List (dtyp × exp dtyp))
    (h : Equiv.Corr.atomD5L gl es = true) :
    KeepS ctx (Vellvm.Utils.ListUtil.map_monad (fun te => denote_exp' (some te.1) te.2) es) := by
  match es, h with
  | [], _ => simp only [Vellvm.Utils.ListUtil.map_monad, ITree.pure_eq]; exact KeepS.ret ctx _
  | (t, e) :: es, h =>
    simp only [Equiv.Corr.atomD5L, Bool.and_eq_true] at h
    simp only [Vellvm.Utils.ListUtil.map_monad, ITree.bind_eq, ITree.pure_eq]
    exact KeepS.bind (KeepS.atom5 ctx gl t e h.1.2) fun _ =>
      KeepS.bind (KeepS.atom5L ctx gl es h.2) fun _ => KeepS.ret ctx _
end

end Atoms

section RunRet
open Vellvm.Semantics.EOU Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Intrinsics
set_option linter.unusedSimpArgs false

/-- **The arguments of an F5 call run in place** (`RelF4.LibInv.callArgs_run` at `tatomD5`): a call
whose operands are F5 atoms with at most `immarg` keeps the state and returns each argument's type
with its value. -/
theorem callArgs_run5 (ctx : CallE ~> CFGtop) (gl : List global_id) (msg : string) :
    ∀ (args : List ((dtyp × exp dtyp) × List param_attr)),
    args.all (fun p => Equiv.Corr.tatomD5 gl p.1 && p.2.all Equiv.Corr.immargD) = true →
    ∀ (s s1 : FusedS) (vs : List (dtyp × dvalue)),
    TauTo (VRun ctx (denote_call_args args msg) s) (Ret (s1, vs)) →
    s1 = s ∧ ∃ dvs, vs = Equiv.Sim.Call.callArgs args dvs ∧
      dvs.length = args.length ∧
      ∀ p v, (p, v) ∈ args.zip dvs → TauTo (VRun ctx (denote_exp' (some p.1.1) p.1.2) s) (Ret (s, v))
  | [], _, s, s1, vs, h => by
    simp only [denote_call_args, Vellvm.Utils.ListUtil.map_monad, ITree.pure_eq] at h
    obtain ⟨rfl, rfl⟩ := vrun_ret_ret h
    exact ⟨rfl, [], rfl, rfl, fun _ _ h => by cases h⟩
  | ((t, e), at') :: args, hA, s, s1, vs, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hA
    obtain ⟨⟨hte, hat⟩, hA⟩ := hA
    have hat' : at'.all Equiv.Corr.memIntrAttrOk = true := by
      rw [List.all_eq_true] at hat ⊢; intro a ha; have := hat a ha
      cases a <;> simp_all [Equiv.Corr.immargD, Equiv.Corr.memIntrAttrOk]
    simp only [denote_call_args, Vellvm.Utils.ListUtil.map_monad, ITree.bind_eq, ITree.pure_eq, bind_bind,
      Equiv.Sim.VIntr.apply_attrs_immarg _ hat', bind_ret_l] at h
    obtain ⟨s2, v, h1, h2⟩ := vrun_bind_ret h
    have hs2 : s2 = s := KeepS.atom5 ctx gl t e
      (by simp only [Equiv.Corr.tatomD5, Bool.and_eq_true] at hte; exact hte.2) s s2 v h1
    subst hs2
    obtain ⟨s3, vs', h3, h4⟩ := vrun_bind_ret h2
    obtain ⟨hvs, hs1⟩ := vrun_ret_ret h4
    subst hvs hs1
    obtain ⟨hs3, dvs, hdv, hlen, hF⟩ := callArgs_run5 ctx gl msg args hA s2 _ vs' h3
    subst hs3 hdv
    refine ⟨rfl, v :: dvs, rfl, by simp [hlen], fun p w hm => ?_⟩
    simp only [List.zip_cons_cons, List.mem_cons] at hm
    rcases hm with hm | hm
    · cases hm; exact h1
    · exact hF p w hm

open Vellvm.Semantics.InterpretationStack in
/-- The proof of `libIntr_run_inv5` (`RelF4.LibInv.libIntr_run_inv'` at `f5frD?`). -/
theorem libIntr_run_inv5' {q : mcfg dtyp} (F : Equiv.Whole.RunHypF3.FTab)
    (i : Equiv.Whole.RunHypF3.VInstrT) (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr)
    (s s' : FusedS) (n : string)
    (hli : GlueF4.libIntr? i = some n)
    {fr : Bool} (hD : Equiv.Corr.f5frD? fr q = true)
    (hi : ∃ d vb, d ∈ q.m_definitions ∧ vb ∈ d.df_instrs.blks ∧ i ∈ vb.blk_code)
    (hrun : Equiv.Whole.RunHypF3.RunsTo F (denote_instr i va) s () s') :
    ∃ (id : instr_id) (dt : dtyp) (args : List ((dtyp × exp dtyp) × List param_attr))
      (anns : List (annotation dtyp)) (md : List (metadata dtyp)) (dvs : List dvalue)
      (σ' : state) (v : dvalue),
      i = ((id, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name n))) args anns []), md) ∧
      dvs.length = args.length ∧
      (∀ p w, (p, w) ∈ args.zip dvs →
        TauTo (VRun (mcfg_ctx F) (denote_exp' (some p.1.1) p.1.2) s) (Ret (s, w))) ∧
      Equiv.Ops.runMemE (handle_intrinsicM (Vellvm.Semantics.LLVMEvents.IntrinsicE.Intrinsic dt n
        (Equiv.Sim.Call.callArgs args dvs) va)) s.1 =
        .raise_ret (σ', Sum.inr v) ∧
      s' = Equiv.Sim.Call.callWrite id v (σ', s.2) := by
  obtain ⟨d, vb, hd, hvb, him⟩ := hi
  obtain ⟨⟨id, ins⟩, md⟩ := i
  rw [Equiv.Sim.HeapCallDec.libIntr?_eq] at hli
  obtain ⟨dt, args, anns, obs, hins, hnone⟩ := Equiv.Sim.HeapCallDecF4.callIntr?_some hli
  subst hins
  obtain ⟨fam, hfam⟩ := Option.ne_none_iff_exists'.1 hnone
  obtain ⟨hins5, hmdp⟩ := Equiv.Whole.InF5Facts.instrOkD5_of_f5frD hD hd hvb him
  have hc : Equiv.Corr.callOkD5 (Equiv.Corr.defNamesD q ++ Equiv.Corr.declNamesD q) (Equiv.Corr.declNamesD q)
      (Equiv.Corr.globNamesD q) (Equiv.Corr.hasAllocaD d) id
      (INSTR_Call (dt, EXP_Ident (ID_Global (Name n))) args anns obs) = true := by
    cases id <;> exact hins5
  have hP := Equiv.Whole.InF5Facts.callOkD5_parts hc
  have hobs : obs = [] := List.isEmpty_iff.1 hP.obsEmpty
  subst hobs
  have hargs := hP.argsOk
  have hanns : anns.all (fun | ANN_tail Tail | ANN_tail Notail => true | _ => false) = true := by
    have h := hP.annsOk
    rw [List.all_eq_true] at h ⊢
    intro a ha; have h1 := h a ha
    cases a <;> first | rfl | (simp at h1) | skip
    all_goals (rename_i t; cases t <;> first | rfl | exact h1)
  have hfa := Equiv.Sim.Call.ann_fun_attributes_tail anns hanns
  have hra : (ann_ret_attributes anns).isEmpty = true := by
    rw [Equiv.Sim.Call.ann_ret_attributes_tail anns hanns]; rfl
  have hmd := metadata_range_posOnly md hmdp
  have hmemF : MemFam fam := by
    have hmem : Name n ∈ Equiv.Corr.defNamesD q ++ Equiv.Corr.declNamesD q :=
      List.contains_iff_mem.1 hP.name
    have hdecl := List.contains_iff_mem.1 (Equiv.Whole.InF5Facts.intr_declared5 hD hmem hnone)
    obtain ⟨vd, hvd, hnm⟩ := List.mem_map.1 hdecl
    have hok : Equiv.Corr.declOkD vd = true :=
      List.all_eq_true.1 (Equiv.Whole.InF5Facts.f5frD?_declOk hD) vd hvd
    have hl : (Equiv.FragX.libDecls.map (·.1)).contains (Name n) = true := by
      simp only [Equiv.Corr.declOkD, Bool.and_eq_true] at hok; rw [← hnm]; exact hok.1.1.1.1.1
    by_cases hm : n = string.ofString "malloc"
    · subst hm; rw [Equiv.Sim.MallocSim4.lookup_malloc] at hfam; cases hfam; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    by_cases hf : n = string.ofString "free"
    · subst hf; rw [Equiv.Sim.FreeSim4.lookup_free] at hfam; cases hfam; exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    have hs := Equiv.Sim.MemIntrCallWalk.memIntr_of_lib hl hnone ⟨hm, hf⟩
    simp only [Equiv.Corr.memIntr?, hfam] at hs
    cases fam <;> simp at hs <;> simp [MemFam]
  have h0 := hrun (VRunner (mcfg_ctx F) Unit) rfl (fun _ => Ret ())
  simp only [VRunner, VRun_ret] at h0
  obtain ⟨msg, heq⟩ := denote_intrCall_eq id dt n args anns md va fam hfam hfa (fun _ => Ret ())
  rw [heq, VRun_bind] at h0
  obtain ⟨⟨s1, vs⟩, ha, hk⟩ := tauTo_bind_ret_inv4 h0
  obtain ⟨rfl, dvs, rfl, hlen, hz⟩ :=
    callArgs_run5 (mcfg_ctx F) (Equiv.Corr.globNamesD q) msg args hargs s s1 vs ha
  obtain ⟨σ', x, hr, hk2⟩ := VRun_intr_inv (mcfg_ctx F) dt n _ va fam hfam hmemF _ _ _ hk
  obtain ⟨v, rfl⟩ := intr_inr _ _ _ _ _ _ _ hr
  have hp := Equiv.Sim.Call.VRun_call_post (VRunner (mcfg_ctx F) Unit) id dt anns md hfa hra hmd
    (fun _ => Ret ()) (σ', s1.2) v
  simp only [VRunner, VRun_ret] at hp
  have hs := Equiv.Whole.RunHypF3.TauTo.ret_ret (Equiv.Whole.RunHypF3.TauTo.ret_of hp hk2)
  refine ⟨id, dt, args, anns, md, dvs, σ', v, rfl, hlen, hz, hr, ?_⟩
  exact (Prod.mk.inj hs).1.symm

end RunRet

/-- **A library-intrinsic call's run at F5** (`RelF4.libIntr_run_inv` with `hD : f5frD? fr q`): a
`malloc`/`free`/memory-intrinsic call that Vellvm runs from `s` to `s'` is `call @n(args)` with no
operand bundles; its arguments evaluate in `s` and leave it unchanged; the intrinsic handler maps
`s`'s memory to a value `v` (`raise_ret`); and `s'` writes `v` to the call's local (`callWrite`). -/
theorem libIntr_run_inv5 {q : mcfg dtyp} (F : Equiv.Whole.RunHypF3.FTab)
    (i : Equiv.Whole.RunHypF3.VInstrT) (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr)
    (s s' : FusedS) (n : string)
    (hli : GlueF4.libIntr? i = some n)
    {fr : Bool} (hD : Equiv.Corr.f5frD? fr q = true)
    (hi : ∃ d vb, d ∈ q.m_definitions ∧ vb ∈ d.df_instrs.blks ∧ i ∈ vb.blk_code)
    (hrun : Equiv.Whole.RunHypF3.RunsTo F (denote_instr i va) s () s') :
    ∃ (id : instr_id) (dt : dtyp) (args : List ((dtyp × exp dtyp) × List param_attr))
      (anns : List (annotation dtyp)) (md : List (metadata dtyp)) (dvs : List dvalue)
      (σ' : state) (v : dvalue),
      i = ((id, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name n))) args anns []), md) ∧
      dvs.length = args.length ∧
      (∀ p w, (p, w) ∈ args.zip dvs →
        TauTo (VRun (mcfg_ctx F) (denote_exp' (some p.1.1) p.1.2) s) (Ret (s, w))) ∧
      Equiv.Ops.runMemE (handle_intrinsicM (Vellvm.Semantics.LLVMEvents.IntrinsicE.Intrinsic dt n
        (Equiv.Sim.Call.callArgs args dvs) va)) s.1 =
        .raise_ret (σ', Sum.inr v) ∧
      s' = Equiv.Sim.Call.callWrite id v (σ', s.2) := by
  exact libIntr_run_inv5' F i va s s' n hli hD hi hrun

/-! ## Examples (rule 6) -/

namespace Examples

open Equiv.Corr.FragmentF5Examples Equiv.Whole.InF5Facts.Examples

/-- **Instance of `hD`**: F4's `memset.ll` (`@main` calls `llvm.memset.p0.i64`, a library
intrinsic, so `GlueF4.libIntr?` holds at that call) is in `f5frD? false`: `libIntr_run_inv5`'s
fragment premise holds on a program with a library-intrinsic call. -/
theorem f5frD_memset : Equiv.Corr.f5frD? false Equiv.Ops.MemIntrStepExamples.memsetV = true := by
  decide +kernel

/-- The argument list of `dblMemV`'s `%a = call double @f(double 2.0)`. -/
def dblMemArgs : List ((dtyp × exp dtyp) × List param_attr) :=
  match dblMemCall.2 with
  | INSTR_Call _ args _ _ => args
  | _ => []

/-- **Instance**: the call's arguments pass `callArgs_run5`'s premise at `dblMemV`'s globals. -/
theorem dblMem_args5 : dblMemArgs.all (fun p =>
    Equiv.Corr.tatomD5 (Equiv.Corr.globNamesD dblMemV) p.1 && p.2.all Equiv.Corr.immargD) = true := by
  decide +kernel

/-- **Mutation (F4)**: F4's `callArgs_run` premise (`tatomD4`) rejects them, so `callArgs_run5`
covers arguments its F4 original does not. -/
theorem dblMem_args_not4 : dblMemArgs.all (fun p =>
    Equiv.Corr.tatomD4 (Equiv.Corr.globNamesD dblMemV) p.1 && p.2.all Equiv.Corr.immargD) = false := by
  decide +kernel

/-- The list is not empty: the instance is not vacuous. -/
theorem dblMemArgs_length : dblMemArgs.length = 1 := by decide +kernel

/-- **Mutation (F5)**: an `x86_fp80` literal argument is not a `tatomD5`. -/
theorem fp80_arg_not5 (u : Hexadecimal.uint) :
    Equiv.Corr.tatomD5 [] (.DTYPE_Base (.DTYPE_FP .FP_x86_fp80), EXP_Float (FS_hex FH_K u)) = false := by
  rfl

end Examples

end Equiv.Whole.LibIntrInvF5
