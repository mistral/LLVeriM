import Equiv.Whole.RunHypF3Reach
import Equiv.Whole.ExamplesRunF3

/-!
# `oob_ub.ll`'s run hypothesis is false (`not_runHypF3_oob_ub`)

On `data/p3d-programs/F3/oob_ub.ll`

```
define i32 @main() {
  %p = alloca i32, align 8
  %q = getelementptr i32, ptr %p, i64 4
  %x = load i32, ptr %q, align 4
  ret i32 %x
}
```

Vellvm's run reaches the `load` (`interpreter_main_entry_F3` for the entry, then two real
`VStep.instr` steps: the `alloca` through `AllocaAux.alloca_run`, the `getelementptr` without flags
through `eval_gep_noflags`, which adds 16 to `%p`). There the load reads 4 bytes at offset 16 of
the 4-byte allocation logged for `%p`: `BadAllocEnd`, so `¬ AccessInRange` and
`¬ RunHypF3 F3_oob_ubP`. So `ExamplesRunF3.agree_F3_oob_ub`, which keeps `hrun`, is vacuous by
design: `oob_ub` is the UB boundary pair. The gep has no `inbounds` flag, so `BadInbounds` is not
involved. Same method as `RunHypF3Reach.not_accessInRange_d45`; nothing is assumed about the run.
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel
open Vellvm.Semantics.Handlers.Memory (memM_interp next_key_with_alignment)
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.EOU
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.Traversal Vellvm.Syntax.ModuleRefs Vellvm.Syntax.RawIdMaps
open Equiv Equiv.Corr Equiv.Whole
open Equiv.Sim Equiv.Sim.VInstr Equiv.Whole.RunHypF3
open Equiv.Whole.RunHypF3Reach (i32 al4 al8 pId ptrT alloca_step alloca_al denote_exp'_gep)
open Equiv.Whole.ExamplesRunF3 (F3_oob_ubP F3_oob_ubV lower_F3_oob_ub)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false
namespace Equiv.Whole.RunHypF3OobUb

def obDf : definition dtyp (cfg dtyp) := F3_oob_ubV.m_definitions[0]!
def obB0 : block dtyp := (blks (df_instrs obDf))[0]!
set_option maxRecDepth 10000 in
theorem ob_defs : F3_oob_ubV.m_definitions = [obDf] := by unfold obDf F3_oob_ubV; rfl

abbrev qId : raw_id := Name (string% "q")
abbrev c4 : int_syntax := Number.IntDecimal (Decimal.Pos Decimal.Nil.D4)
/-- `getelementptr i32, ptr %p, i64 4` (no flags). -/
abbrev gepQ : instr dtyp :=
  INSTR_Op (OP_GetElementPtr gep_no_flags i32 (ptrT, EXP_Ident (ID_Local pId))
    [(DTYPE_Base (DTYPE_I 64), EXP_Integer c4)])

set_option maxRecDepth 10000 in
theorem ob_facts : RM.find (init (df_instrs obDf)) (ocfg_map (blks (df_instrs obDf))) = some obB0 ∧
    (df_args obDf).length = 0 ∧ ∃ mdA mdG mdL c,
    blk_code obB0 = [((IId pId, INSTR_Alloca i32 [al8]), mdA),
      ((IId qId, gepQ), mdG),
      ((IId (Name (string% "x")), INSTR_Load i32 (ptrT, EXP_Ident (ID_Local qId)) [al4]), mdL)] ++ c :=
  ⟨rfl, rfl, _, _, _, [], rfl⟩

def dv4 : dvalue :=
  match Vellvm.Semantics.Denotation.denote_int_syntax_as_int (DTYPE_Base (DTYPE_I 64)) c4 with
  | raise_ret v => v
  | _ => DVALUE_Base DVALUE_Poison
def isRet4 : EOU dvalue → Bool
  | raise_ret _ => true
  | _ => false
open Vellvm.Semantics.Operations.Gep (gep_steps) in
def steps16 : EOUP (List (Z × Z)) → Bool
  | raise_ret (some [(k, sz)]) => k.toInt * sz.toInt == 16
  | _ => false
theorem c4_ret : isRet4 (Vellvm.Semantics.Denotation.denote_int_syntax_as_int (DTYPE_Base (DTYPE_I 64)) c4) = true := by
  decide +kernel
theorem c4_steps : steps16 (Vellvm.Semantics.Operations.Gep.gep_steps i32 [dv4]) = true := by
  decide +kernel
theorem atom_c4 (l : _) : atomVal l (some (DTYPE_Base (DTYPE_I 64))) (EXP_Integer c4) = some dv4 := by
  have h := c4_ret
  show (match Vellvm.Semantics.Denotation.denote_int_syntax_as_int (DTYPE_Base (DTYPE_I 64)) c4 with
      | raise_ret v => some v
      | _ => none) = some dv4
  unfold dv4
  revert h
  generalize Vellvm.Semantics.Denotation.denote_int_syntax_as_int (DTYPE_Base (DTYPE_I 64)) c4 = r
  cases r <;> simp [isRet4]
theorem gep_c4 (a : Z) (pr : _) : ∃ a',
    Vellvm.Semantics.Operations.Gep.eval_gep gep_no_flags i32 (DVALUE_Base (DVALUE_Pointer (a, pr)))
      [dv4] = raise_ret (DVALUE_Base (DVALUE_Pointer (a', pr))) ∧ a'.toInt = a.toInt + 16 := by
  rw [Equiv.Ops.eval_gep_noflags]
  have h := c4_steps
  revert h
  generalize Vellvm.Semantics.Operations.Gep.gep_steps i32 [dv4] = r
  intro h
  match r, h with
  | raise_ret (some [(k, sz)]), h =>
    simp only [steps16, beq_iff_eq] at h
    refine ⟨_, rfl, ?_⟩
    show (a + _).toInt = _
    rw [Z.toInt_add', Equiv.Ops.gep_offset_toInt]
    simp [Equiv.Ops.vsum, h]

/-- The `gepQ` step: the result is `%p + 16`, with the same provenance. -/
theorem gepQ_step (F : FTab) (md : List (metadata dtyp)) (va : Option _) (s : FusedS)
    (a : Z) (pr : _) (hx : Maps.lookup pId (locals s) = some (DVALUE_Base (DVALUE_Pointer (a, pr)))) :
    ∃ a', a'.toInt = a.toInt + 16 ∧
      RunsTo F (denote_instr ((IId qId, gepQ), md) va) s ()
        (withLocals s (Maps.add qId (DVALUE_Base (DVALUE_Pointer (a', pr))) (locals s))) := by
  obtain ⟨a', hg, ha'⟩ := gep_c4 a pr
  refine ⟨a', ha', ?_⟩
  intro T O r _ k
  rw [denote_instr_op, bind_bind, denote_exp'_gep, bind_bind]
  refine (VRun_atom r (some ptrT) (EXP_Ident (ID_Local pId)) _ s _ hx).trans ?_
  simp only [Vellvm.Utils.ListUtil.map_monad, ITree.bind_eq, ITree.pure_eq, bind_bind, bind_ret_l]
  refine (VRun_atom r _ _ _ s _ (atom_c4 _)).trans ?_
  rw [hg, VRun_EOU_ret, lwrite_eq, bind_vis]
  refine (r.write _ _ _ s).trans (.of_eq ?_)
  simp only [bind_ret_l]

theorem ss_i32 : (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32).toNat = 4 := by decide +kernel

/-- **`AccessInRange` fails on `oob_ub.ll`**: Vellvm's run reaches the `load` of 4 bytes at offset
16 of `%p`'s 4-byte allocation (`BadAllocEnd`). -/
theorem not_accessInRange_oob_ub : ¬ AccessInRange F3_oob_ubP := by
  intro hA
  have hrv : runV F3_oob_ubP = interpreter [string.ofString "todo"] (link_all [F3_oob_ubP] []) :=
    congrArg (fun a => interpreter [a] (link_all [F3_oob_ubP] [])) (by decide +kernel)
  obtain ⟨F, fv, pa, s0, h1, hfv, -, -, -, -, -, -, hVE, hprov⟩ :=
    Equiv.Ops.MemInvInitMain.interpreter_main_entry_F3 (link_all [F3_oob_ubP] []) F3_oob_ubV [obDf] obDf
      lower_F3_oob_ub rfl rfl ob_defs
      (by decide +kernel) (by intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; subst hd; decide +kernel)
      (by decide +kernel) (by simp) (by rw [Equiv.Sim.VMainF1.main_str]; rfl)
  have hpin : EntryPin (lower F3_oob_ubP) s0 :=
    lower_F3_oob_ub ▸ entryPin_of_entry rfl rfl hVE (by rw [ob_defs]; exact hprov)
  obtain ⟨hfind, hlen, mdA, mdG, mdL, c, hcode⟩ := ob_facts
  have hcomb : combine_lists_varargs (df_args obDf) (mainArgs pa) = raise_ret ([], mainArgs pa) := by
    generalize df_args obDf = l at hlen
    match l, hlen with
    | [], _ => rfl
  let σp : state := mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance
  obtain ⟨σv1, va, hva1, σv2, hva2, -⟩ := Equiv.Sim.VInstr.va_ok σp pa _ _ rfl
  let s := callStV s0 σv2 []
  have hx0 : VMainEntry F3_oob_ubV F fv (mainArgs pa) s0 ⟨entryFrm obDf obB0 (some va), [], s, fun _ => none⟩ :=
    ⟨obDf, obB0, [], mainArgs pa, σv1, σv2, va, by rw [ob_defs]; simp, by rw [Equiv.Sim.VMainF1.main_str]; rfl,
      hfv, hfind, hcomb, hva1, hva2, rfl⟩
  -- the alloca
  have hAl := alloca_al i32 8 s.1 rfl
  generalize next_key_with_alignment s.1.state_memory_stack.Memory_stack_memory 8 = addr at hAl
  generalize Vellvm.Semantics.Interfaces.Provenance.next_provenance s.1.state_provenance = aid at hAl
  generalize Equiv.Bridge.VState.allocStack _ aid addr
    (Vellvm.Utils.ListUtil.concat_acc (Vellvm.Utils.ListUtil.repeatN 1 (generate_poison_bytes i32))) = σ1 at hAl
  let pv : dvalue := DVALUE_Base (DVALUE_Pointer (addr, some [aid]))
  let s1 := withLocals (σ1, s.2) (Maps.add pId pv (locals s))
  let le : LogE := ⟨addr, 1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32, declAlign i32 [al8]⟩
  let log1 : N → Option LogE := fun a => if a = aid then some le else none
  have hrunA : RunsTo F (denote_instr ((IId pId, INSTR_Alloca i32 [al8]), mdA) (some va)) s () s1 :=
    alloca_step F pId i32 [al8] mdA (some va) rfl s σ1 pv hAl
  have hlp : Maps.lookup pId (locals s1) = some pv := RMLaw.lookup_add_eq _ _ _
  have st1 := VStep.instr (q := F3_oob_ubV) (F := F) (entryFrm obDf obB0 (some va)) _ _ [] s s1 (fun _ => none) log1
    (by show obB0.blk_code = _; rw [hcode]; rfl) rfl hrunA ⟨1, pv, addr, aid, rfl, hlp, rfl, rfl⟩
  -- the getelementptr
  let cL := ((IId (Name (string% "x")), INSTR_Load i32 (ptrT, EXP_Ident (ID_Local qId)) [al4]), mdL) :: c
  let fr1 : VFrm := { entryFrm obDf obB0 (some va) with code := ((IId qId, gepQ), mdG) :: cL }
  obtain ⟨a2, ha2, hg⟩ := gepQ_step F mdG (some va) s1 addr (some [aid]) hlp
  let pq : dvalue := DVALUE_Base (DVALUE_Pointer (a2, some [aid]))
  let s2 := withLocals s1 (Maps.add qId pq (locals s1))
  have st2 := VStep.instr (q := F3_oob_ubV) (F := F) fr1 _ _ [] s1 s2 log1 log1 rfl rfl hg rfl
  have hlq : Maps.lookup qId (locals s2) = some pq := by
    simp only [s2, locals_withLocals]; exact RMLaw.lookup_add_eq _ _ _
  have hR : Reach F3_oob_ubP F ⟨{ fr1 with code := cL }, [], s2, log1⟩ :=
    ⟨fv, mainArgs pa, s0, _, hrv ▸ h1, lower_F3_oob_ub ▸ hx0,
      lower_F3_oob_ub ▸ .step (st1.pin rfl rfl) (.step (st2.pin rfl rfl) (.refl _)), hpin, ⟨_, rfl⟩⟩
  refine hA F _ hR (Or.inr ⟨i32, _, ptrT, EXP_Ident (ID_Local qId), pq, a2, aid, le, rfl, ?_, rfl, ?_, ?_⟩)
  · intro T O r _ k
    exact VRun_atom r _ _ k _ pq hlq
  · exact ite_eq_left_of_eq_true _ _ (eq_self aid)
  · have hsz : (1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32).toNat = 4 := by decide +kernel
    show inAlloc (a2.toInt - addr.toInt) (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32).toNat
      (1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32).toNat = false
    rw [ss_i32, hsz, ha2]
    simp [inAlloc]; omega

/-- **`RunHypF3` is false on `oob_ub.ll`**, so `agree_F3_oob_ub` (which keeps `hrun`) is vacuous:
`oob_ub` is the UB boundary pair, not a pair left to do. -/
theorem not_runHypF3_oob_ub : ¬ GlueF3.RunHypF3 F3_oob_ubP := fun h => not_accessInRange_oob_ub h.1

end Equiv.Whole.RunHypF3OobUb
