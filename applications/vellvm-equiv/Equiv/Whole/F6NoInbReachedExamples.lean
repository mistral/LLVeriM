import Equiv.Whole.F6FullNoInbF6aEntry
import Equiv.Whole.F6Mutations
import Equiv.Whole.InboundsSmall
import Equiv.Examples.P3dF6

/-!
# Rule 6 for `noInboundsWild_of_F6a_proof`, at reached positions of corpus programs

`F6FullNoInbF6a.noInboundsWild_of_F6a_proof : ∀ p m, InF6a p → CorrP p m → NoInboundsWild p`
(`F6FullNoInbF6aEntry.lean:379`). The position-level examples are in `F6NoInbExamples`. Here the
instance and the mutation are whole programs, at positions reached on Vellvm's run.

**Instance**: `docs/hypotheses/ubfree/gep_in_inbounds.ll` (`InboundsSmall.ginP`), i.e.
`%p = alloca [2 x i32], align 4; %q = getelementptr inbounds i32, ptr %p, i64 1; ret i32 0`.
- It is in F6a (`inF6a_gin`, kernel), and `CorrP` holds (`corrP_gin`).
- From `@main`'s pinned entry (`F6Mutations.reach6_main0_entry`), the `alloca` is one `VStep6`. The
  reached position after it has the `inbounds` gep at its head (`gin_reach_gep`). There the base
  `%p` evaluates to `(addr, some [aid])` with `0 < addr`, and the index evaluates to `1`.
- The gep meets every conjunct of `BadInboundsWild` except the wildcard base: it is `inbounds`,
  `gep_steps` succeeds and the index is not zero (`gin_gep_shape`).
- `gin_reached_not_bad` applies the theorem at that position.
- Here `¬ BadInboundsWild` already follows from the base's provenance `some [aid]`: the instance
  shows that the theorem's hypotheses hold at a reached `inbounds` gep, and the mutation below
  carries its content, since a wildcard base needs an `inttoptr`.
- `gin_opNW_reached` instantiates every hypothesis of
  `F6FullNoInbF6a.OpNWAt` at the reached `%q = getelementptr …` head: `InF6a`, `Reach6`,
  `NoWildProv6` (from `noWildProv6_reach6_proof`), the head, and a run of the operation with its
  value, pinned to the pointer `(addr + 4, some [aid])` (`gin_eval_gep`, not poison). `opNW` then
  gives the conclusion: no wildcard pointer in the value.

**Mutation**: `prv_gep_inbounds_oob.ll` from the third-party corpus, i.e.
`%a = alloca [8 x i8], align 4; %xa = ptrtoint ptr %a to i64; %y = add i64 %xa, 2;
%r = inttoptr i64 %y to ptr; %g = getelementptr inbounds i8, ptr %r, i64 16; store …`.
- It is in F6 (`inF6_…`), and `CorrP` holds (`corrP_…`, `Equiv.Examples.P3dF6`). It is not in F6a:
  its one `inttoptr` makes `noIntToPtr` false (`noIntToPtr_oob`).
- After four `VStep6`s from the entry, the head is the `inbounds` gep on `(A, none)`, where
  `A = (addr mod 2^64 + 2) mod 2^64 ≠ 0`. That position is `BadInboundsWild` (`oob_reach_bad`), so
  `¬ NoInboundsWild` holds (`not_noInboundsWild_oob`).
- `inF6a_load_bearing`: without the `noIntToPtr` half of `InF6a`, the statement is false.

Standard axioms only; no `sorry`, no `native_decide`.
-/

namespace Equiv.Whole.F6NoInbReachedExamples
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps Vellvm.Semantics.EOU
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

open Equiv.Whole.InboundsSmall (ginP ginV ginDf ginB0 lower_gin gin_defs gin_globs gin_find gin_code dv1
  atom_one)

abbrev ptrT : dtyp := DTYPE_Base DTYPE_Pointer
abbrev i64T : dtyp := DTYPE_Base (DTYPE_I 64)
abbrev i8T : dtyp := DTYPE_Base (DTYPE_I 8)

/-! ## The instance: `gep_in_inbounds.ll` -/

def ginM : LLVM2Lean.IR.Module := ll_file% "docs/hypotheses/ubfree/gep_in_inbounds.ll"

/-- **`gep_in_inbounds.ll` is in F6a** (in F6, no `inttoptr`), by the kernel. -/
theorem inF6a_gin : InF6a ginP := ⟨by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 100000 in
theorem corrP_gin : CorrP ginP ginM :=
  ⟨lower_gin ▸ corr?_sound' (by decide +kernel), protoRel?_sound (by decide +kernel)⟩

set_option maxRecDepth 100000 in
theorem modF4_gin : Equiv.Ops.MemInvInitF4.ModF4 (lower ginP) ginM where
  globals := by rw [lower_gin]; exact Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by rw [lower_gin]; decide +kernel
  nodup := by rw [lower_gin]; decide +kernel
  noKernel := by decide +kernel

/-- `getelementptr inbounds i32, ptr %p, i64 1`. -/
abbrev ginOp : exp dtyp :=
  OP_GetElementPtr (mk_gep_flags true false false) InboundsReach.i32
    (ptrT, EXP_Ident (ID_Local InboundsReach.pId)) [(InboundsReach.i64, InboundsSmall.one)]

/-- The gep's flags, steps and index: `inbounds`, `gep_steps` succeeds, the index is not zero.
Only the wildcard base is missing from `BadInboundsWild`. -/
theorem gin_gep_shape : (mk_gep_flags true false false).gep_inbounds = true ∧
    RunHypF3Examples.stepsOk (Vellvm.Semantics.Operations.Gep.gep_steps InboundsReach.i32 [dv1]) = true ∧
    ([dv1].all fun w => Vellvm.Semantics.Operations.Gep.gep_index w == some 0) = false :=
  ⟨rfl, by decide +kernel, by decide +kernel⟩

theorem lowBound_gin : Equiv.Ops.MemInvInitF4.lowBound (lower ginP) < 100 := by
  rw [lower_gin]; decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
/-- **The gep of `gep_in_inbounds.ll` is reached on Vellvm's run**, under F6's machine. After the
`alloca` (one `VStep6` from `@main`'s pinned entry), the head is `%q = getelementptr inbounds …`.
There `%p` is `(addr, some [aid])` with `0 < addr`. -/
theorem gin_reach_gep : ∃ (F : FTab) (x : VPos) (md : List (metadata dtyp)) (c : code dtyp) (addr : Z)
    (aid : N), Reach6 ginP F x ∧ x.top.code = ((IId InboundsReach.qId, INSTR_Op ginOp), md) :: c ∧
    Maps.lookup InboundsReach.pId (locals x.st) = some (Equiv.Ops.vptr (addr, some [aid])) ∧
    0 < addr.toInt ∧ addr.toInt < 200 := by
  obtain ⟨mdA, mdG, -, -, -, -, hcode, -⟩ := gin_code
  have hlb := lowBound_gin
  obtain ⟨F, x, hR, hx, -, -, hK, -⟩ := F6Mutations.reach6_main0_entry ginP ginM ginDf ginB0 modF4_gin
    (by rw [lower_gin]; decide +kernel) (by rw [lower_gin]; decide +kernel)
    (by rw [gin_globs]; decide) (by rw [gin_globs]; decide)
    (by rw [gin_defs]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold ginDf ginV; rfl) (by unfold ginDf ginV; rfl) gin_find
  have hxc : x.top.code = (InboundsReach.allocaI, mdA) :: [(InboundsSmall.gepI, mdG)] := by
    rw [hx, hcode]
  let s := x.st
  have hnk := Equiv.Ops.MemInvInitF4.nextKey_le (by omega) hK 4
  have hAl := RunHypF3Reach.alloca_al InboundsReach.arrT 4 s.1 rfl
  generalize haddr : Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
    s.1.state_memory_stack.Memory_stack_memory 4 = addr at hAl
  have h0 : (0 : Int) < addr.toInt := by rw [← haddr]; exact hnk.1
  have h1 : addr.toInt < 200 := by
    have := hnk.2; rw [haddr] at this; have h4 : (4 : N).toNat = 4 := rfl; rw [h4] at this; omega
  generalize Vellvm.Semantics.Interfaces.Provenance.next_provenance s.1.state_provenance = aid at hAl
  generalize Equiv.Bridge.VState.allocStack _ aid addr _ = σ1 at hAl
  let pv : dvalue := DVALUE_Base (DVALUE_Pointer (addr, some [aid]))
  let s1 := withLocals (σ1, s.2) (Maps.add InboundsReach.pId pv (locals s))
  have hrunA : RunsTo F (denote_instr (InboundsReach.allocaI, mdA) x.top.va) s () s1 :=
    RunHypF3Reach.alloca_step F _ InboundsReach.arrT [InboundsReach.al4] mdA x.top.va rfl s σ1 pv hAl
  have hlp : Maps.lookup InboundsReach.pId (locals s1) = some pv := Equiv.Sim.RMLaw.lookup_add_eq _ _ _
  let le : LogE := ⟨addr, 1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp InboundsReach.arrT,
    declAlign InboundsReach.arrT [InboundsReach.al4]⟩
  let log1 : N → Option LogE := fun a => if a = aid then some le else x.log a
  have st1 := F6Mutations.vstep6_instr (q := lower ginP) x.top _ _ x.callers s s1 x.log log1
    hxc rfl hrunA ⟨1, pv, addr, aid, rfl, hlp, rfl, rfl⟩ ⟨rfl, rfl⟩ rfl
  exact ⟨F, _, mdG, [], addr, aid, F6Mutations.Reach6.steps hR (.step st1 (.refl _)), rfl, hlp, h0, h1⟩

/-- **Instance** (rule 6, theorem level): at the reached `inbounds` gep of `gep_in_inbounds.ll`,
`noInboundsWild_of_F6a_proof` (from `inF6a_gin`, `corrP_gin`) gives `¬ BadInboundsWild`. -/
theorem gin_reached_not_bad : ∃ F x, Reach6 ginP F x ∧
    (∃ md c, x.top.code = ((IId InboundsReach.qId, INSTR_Op ginOp), md) :: c) ∧
    (∃ addr aid, 0 < addr.toInt ∧
      EvalTo F (some ptrT) (EXP_Ident (ID_Local InboundsReach.pId)) x.st (Equiv.Ops.vptr (addr, some [aid]))) ∧
    ¬ BadInboundsWild F x := by
  obtain ⟨F, x, md, c, addr, aid, hR, hc, hl, h0, -⟩ := gin_reach_gep
  exact ⟨F, x, hR, ⟨md, c, hc⟩, ⟨addr, aid, h0, fun r _ k => VRun_atom r _ _ k _ _ hl⟩,
    F6FullNoInbF6a.noInboundsWild_of_F6a_proof ginP ginM inF6a_gin corrP_gin F x hR⟩

open Vellvm.Semantics.Operations.Gep in
def isSteps14 : Vellvm.Semantics.EOU.EOUP (List (Z × Z)) → Bool
  | raise_ret (some [(k, sz)]) => k.toInt == 1 && sz.toInt == 4
  | _ => false

open Vellvm.Semantics.Operations.Gep in
theorem steps14 : gep_steps InboundsReach.i32 [dv1] = raise_ret (some [(1, 4)]) := by
  have h : isSteps14 (gep_steps InboundsReach.i32 [dv1]) = true := by decide +kernel
  revert h
  generalize gep_steps InboundsReach.i32 [dv1] = r
  intro h
  match r, h with
  | raise_ret (some [(k, sz)]), h =>
    simp only [isSteps14, Bool.and_eq_true, beq_iff_eq] at h
    have hk : k = 1 := Equiv.Bridge.Num.Z_toInt_inj (by rw [h.1]; rfl)
    have hs : sz = 4 := Equiv.Bridge.Num.Z_toInt_inj (by rw [h.2]; rfl)
    subst hk hs; rfl

open Vellvm.Semantics.Operations.Gep in
/-- **Vellvm's `eval_gep` of the instance's gep is the in-bounds pointer** `(addr + 4, pr)`, not
poison, for a base address in `(0, 200)`. -/
theorem gin_eval_gep (addr : Z) (pr : _) (h0 : 0 < addr.toInt) (h1 : addr.toInt < 200) :
    ∃ a', a'.toInt = addr.toInt + 4 ∧
      eval_gep (mk_gep_flags true false false) InboundsReach.i32 (Equiv.Ops.vptr (addr, pr)) [dv1] =
        raise_ret (Equiv.Ops.vptr (a', pr)) := by
  have e := Equiv.Ops.eval_gep_steps (mk_gep_flags true false false) InboundsReach.i32 (addr, pr) [dv1] _ steps14
  have ht : gep_trunc_violated (mk_gep_flags true false false) [dv1] = false := by decide +kernel
  have ham : addr % Z.pow 2 gep_index_bits = addr := by
    apply Equiv.Bridge.Num.Z_toInt_inj
    have e : addr % Z.pow 2 gep_index_bits = Z.modulo addr (Z.pow 2 gep_index_bits) := rfl
    rw [e, Equiv.Bridge.Num.Z_modulo_toInt_of_nonneg _ _ (by rw [Equiv.Ops.pow64_toInt']; omega),
      Equiv.Ops.pow64_toInt']
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have hs : ∀ s ∈ ([(1, 4)] : List (Z × Z)), s.1.toInt = 1 ∧ s.2.toInt = 4 := by
    intro s hs; simp at hs; subst hs; exact ⟨rfl, rfl⟩
  have hp : ∀ j ≤ ([(1, 4)] : List (Z × Z)).length,
      (0:Int) ≤ (0 : Z).toInt + Equiv.Ops.vsum (([(1, 4)] : List (Z × Z)).take j) ∧
      (0 : Z).toInt + Equiv.Ops.vsum (([(1, 4)] : List (Z × Z)).take j) ≤ 4 := by
    intro j hj
    simp only [List.length_cons, List.length_nil] at hj
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hj with rfl | rfl <;> decide +kernel
  have hnusw := Equiv.Ops.nusw_ok_true [(1, 4)] addr 0 0 4
    (fun s hs' => by have := hs s hs'; omega) hp (by omega) (by omega) (by omega) (by omega) (by omega)
  have hviol : gep_flags_violated (mk_gep_flags true false false) addr [(1, 4)] = false := by
    have hne : Z.eqb addr 0 = false := by
      rw [Equiv.Bridge.Num.Z_eqb_toInt]; simp only [beq_eq_false_iff_ne]; show addr.toInt ≠ 0; omega
    simp only [gep_flags_violated, ham, hnusw, hne, Bool.not_true, Bool.and_false, Bool.or_false]
    rfl
  rw [hviol, ht] at e
  refine ⟨_, ?_, e⟩
  show (addr + gep_offset [(1, 4)]).toInt = _
  rw [Z.toInt_add', Equiv.Ops.gep_offset_toInt]; rfl

set_option maxRecDepth 100000 in
/-- **`OpNWAt`'s hypotheses at a reached `%id = op` head of a corpus F6a program**. At
`gep_in_inbounds.ll`'s reached `%q = getelementptr inbounds i32, ptr %p, i64 1`:
`InF6a`, `Reach6`, `NoWildProv6` (`noWildProv6_reach6_proof`), the head, and a run of the
operation to its value `v`, pinned to the in-bounds pointer `(addr + 4, some [aid])` (not poison:
`dvPtrsDeep v` is that one pointer). `opNW` gives the arm's conclusion:
no wildcard pointer in `v`. -/
theorem gin_opNW_reached : ∃ (F : FTab) (x : VPos) (md : List (metadata dtyp)) (c : code dtyp) (v : dvalue)
    (a' : Z) (aid : N),
    InF6a ginP ∧ Reach6 ginP F x ∧ F6FullNoInbF6a.NoWildProv6 x ∧
    x.top.code = ((IId InboundsReach.qId, INSTR_Op ginOp), md) :: c ∧
    RunsTo F (denote_exp' none ginOp) x.st v x.st ∧
    v = Equiv.Ops.vptr (a', some [aid]) ∧ 0 < a'.toInt ∧
    F6FullNoInbF6a.dvPtrsDeep v = [(a', some [aid])] ∧
    ∀ k ∈ F6FullNoInbF6a.dvPtrsDeep v, k.2 ≠ none := by
  obtain ⟨F, x, md, c, addr, aid, hR, hc, hl, h0, h1⟩ := gin_reach_gep
  obtain ⟨ws, hw⟩ := corrP_gin.1
  have hN := F6FullNoInbF6a.noWildProv6_reach6_proof ginP ws ginM F x hw inF6a_gin hR
  obtain ⟨a', ha', hv⟩ := gin_eval_gep addr (some [aid]) h0 h1
  have hr : RunsTo F (denote_exp' none ginOp) x.st (Equiv.Ops.vptr (a', some [aid])) x.st := by
    intro T O r _ k
    rw [RunHypF3Reach.denote_exp'_gep, bind_bind]
    refine (VRun_atom r (some ptrT) (EXP_Ident (ID_Local InboundsReach.pId)) _ x.st _ hl).trans ?_
    simp only [Vellvm.Utils.ListUtil.map_monad, ITree.bind_eq, ITree.pure_eq, bind_bind, bind_ret_l]
    refine (VRun_atom r _ _ _ x.st _ (atom_one _)).trans ?_
    rw [hv, VRun_EOU_ret]
    exact .refl _
  exact ⟨F, x, md, c, _, a', aid, inF6a_gin, hR, hN, hc, hr, rfl, by omega, rfl,
    F6FullNoInbF6a.opNW ginOp F x _ md c x.st _ inF6a_gin hR hN hc hr⟩

/-! ## The mutation: `prv_gep_inbounds_oob.ll` -/

local notation "oobP" => Equiv.Examples.P3dF6.s0_provenance_prv_gep_inbounds_oobP
local notation "oobV" => Equiv.Examples.P3dF6.s0_provenance_prv_gep_inbounds_oobV
local notation "oobM" => Equiv.Examples.P3dF6.s0_provenance_prv_gep_inbounds_oobM
local notation "lower_oob" => Equiv.Examples.P3dF6.lower_s0_provenance_prv_gep_inbounds_oob

set_option maxRecDepth 100000 in
theorem modF4_oob : Equiv.Ops.MemInvInitF4.ModF4 (lower oobP) oobM where
  globals := by rw [lower_oob]; exact Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by rw [lower_oob]; decide +kernel
  nodup := by rw [lower_oob]; decide +kernel
  noKernel := by decide +kernel

def oobDf : definition dtyp (cfg dtyp) := (oobV).m_definitions[0]!
def oobB0 : block dtyp := (blks (df_instrs oobDf))[0]!
abbrev aId : raw_id := Name (string% "a")
abbrev xaId : raw_id := Name (string% "xa")
abbrev yId : raw_id := Name (string% "y")
abbrev rId : raw_id := Name (string% "r")
abbrev gId : raw_id := Name (string% "g")
abbrev arr8 : dtyp := DTYPE_Array false 8 i8T
abbrev n2 : int_syntax := Number.IntDecimal (Decimal.Pos (Decimal.D2 Decimal.Nil))
abbrev c16 : exp dtyp := EXP_Integer (Number.IntDecimal (Decimal.Pos (Decimal.D1 (Decimal.D6 Decimal.Nil))))
/-- `getelementptr inbounds i8, ptr %r, i64 16`. -/
abbrev oobGep : exp dtyp :=
  OP_GetElementPtr (mk_gep_flags true false false) i8T (ptrT, EXP_Ident (ID_Local rId)) [(i64T, c16)]
def dv16 : dvalue := DVALUE_Base (DVALUE_I 64 (Vellvm.Semantics.VellvmIntegers.repr
  (Vellvm.Semantics.Attributes.denote_int_syntax (Number.IntDecimal (Decimal.Pos (Decimal.D1 (Decimal.D6 Decimal.Nil)))))))
theorem atom_c16 (l : Vellvm.Semantics.Handlers.Local.local_env) : atomVal l (some i64T) c16 = some dv16 := rfl

set_option maxRecDepth 10000 in
theorem oob_facts : (oobV).m_definitions = [oobDf] ∧ (oobV).m_globals = [] ∧
    RM.find (init (df_instrs oobDf)) (ocfg_map (blks (df_instrs oobDf))) = some oobB0 ∧
    df_args oobDf = [] ∧
    ∃ md1 md2 md3 md4 md5 c, oobB0.blk_code =
      ((IId aId, INSTR_Alloca arr8 [InboundsReach.al4]), md1) ::
      ((IId xaId, INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) ptrT (EXP_Ident (ID_Local aId)) i64T)), md2) ::
      ((IId yId, INSTR_Op (OP_IBinop (ibinop.Add false false) i64T (EXP_Ident (ID_Local xaId))
        (EXP_Integer n2))), md3) ::
      ((IId rId, INSTR_Op (OP_Conversion (CONV_Impure Inttoptr) i64T (EXP_Ident (ID_Local yId)) ptrT)), md4) ::
      ((IId gId, INSTR_Op oobGep), md5) :: c :=
  ⟨by unfold oobDf Equiv.Examples.P3dF6.s0_provenance_prv_gep_inbounds_oobV; rfl,
    by unfold Equiv.Examples.P3dF6.s0_provenance_prv_gep_inbounds_oobV; rfl,
    by unfold oobB0 oobDf Equiv.Examples.P3dF6.s0_provenance_prv_gep_inbounds_oobV; rfl,
    by unfold oobDf Equiv.Examples.P3dF6.s0_provenance_prv_gep_inbounds_oobV; rfl,
    _, _, _, _, _, _, by unfold oobB0 oobDf Equiv.Examples.P3dF6.s0_provenance_prv_gep_inbounds_oobV; rfl⟩

theorem lowBound_oob : Equiv.Ops.MemInvInitF4.lowBound (lower oobP) < 100 := by
  rw [lower_oob]; decide +kernel

/-- One `ptrtoint` step from a local pointer, with its value (`F6Mutations.ptrtoint_local_step`
keeps only the step). -/
theorem ptrtoint_local_val (F : FTab) (dst x : raw_id) (md : List (metadata dtyp)) (va : Option _)
    (s : FusedS) (a : Vellvm.Semantics.Interfaces.Pointer.ptr)
    (hx : Maps.lookup x (locals s) = some (DVALUE_Base (DVALUE_Pointer a))) :
    ∃ i, RunsTo F (denote_instr ((IId dst, INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint)
        (DTYPE_Base DTYPE_Pointer) (EXP_Ident (ID_Local x)) (DTYPE_Base (DTYPE_I 64)))), md) va) s ()
      (withLocals s (Maps.add dst (DVALUE_Base (DVALUE_I 64 i)) (locals s))) ∧
      (dvalue_base_int_unsigned (DVALUE_I 64 i)).toInt = a.1.toInt % 2^64 := by
  obtain ⟨i, hi, hv⟩ := F6Mutations.ptrtoint_mem s.1 a
  refine ⟨i, ?_, hv⟩
  intro T O r _ k
  rw [denote_instr_op, bind_bind, F6Mutations.denote_exp'_convImpure, bind_bind]
  refine (VRun_atom r _ (EXP_Ident (ID_Local x)) _ s _ hx).trans ?_
  refine (Run_vis_mem r _ _ s _ _ hi).trans ?_
  rw [lwrite_eq, bind_vis, bind_vis]
  refine (r.write _ _ _ (s.1, s.2)).trans (.of_eq ?_)
  simp only [bind_ret_l]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
/-- **Mutation** (rule 6): on Vellvm's run of `prv_gep_inbounds_oob.ll`, the `inbounds` gep on
`inttoptr (ptrtoint %a + 2)` is reached with the wildcard base `(A, none)`, `A ≠ 0`: a
`BadInboundsWild` position. -/
theorem oob_reach_bad : ∃ F x, Reach6 oobP F x ∧ BadInboundsWild F x := by
  obtain ⟨hdf, hgl, hfind, hargs, md1, md2, md3, md4, md5, c, hcode⟩ := oob_facts
  obtain ⟨F, x, hR, hx, -, -, hK, -⟩ := F6Mutations.reach6_main0_entry oobP oobM oobDf oobB0 modF4_oob
    (by rw [lower_oob]; decide +kernel) (by rw [lower_oob]; decide +kernel)
    (by rw [lower_oob, hgl]; decide) (by rw [lower_oob, hgl]; decide)
    (by rw [lower_oob, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold oobDf; rfl) hargs hfind
  have hlb := lowBound_oob
  let cG : code dtyp := ((IId gId, INSTR_Op oobGep), md5) :: c
  let cR : code dtyp :=
    ((IId rId, INSTR_Op (OP_Conversion (CONV_Impure Inttoptr) i64T (EXP_Ident (ID_Local yId)) ptrT)), md4) :: cG
  let cY : code dtyp := ((IId yId, INSTR_Op (OP_IBinop (ibinop.Add false false) i64T (EXP_Ident (ID_Local xaId))
        (EXP_Integer n2))), md3) :: cR
  let cX : code dtyp :=
    ((IId xaId, INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) ptrT (EXP_Ident (ID_Local aId)) i64T)), md2) :: cY
  have hxc : x.top.code = ((IId aId, INSTR_Alloca arr8 [InboundsReach.al4]), md1) :: cX := by
    rw [hx, hcode]
  -- the `alloca`
  let s := x.st
  have hnk := Equiv.Ops.MemInvInitF4.nextKey_le (by omega) hK 4
  have hAl := RunHypF3Reach.alloca_al arr8 4 s.1 rfl
  generalize haddr : Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
    s.1.state_memory_stack.Memory_stack_memory 4 = addr at hAl
  have hnk' : addr.toInt ≤ (Equiv.Ops.MemInvInitF4.lowBound (lower oobP) + 13 : Nat) + (4 : N).toNat := by
    rw [← haddr]; exact hnk.2
  have h4 : (4 : N).toNat = 4 := rfl
  rw [h4] at hnk'
  have h0 : (0 : Int) < addr.toInt := by rw [← haddr]; exact hnk.1
  generalize Vellvm.Semantics.Interfaces.Provenance.next_provenance s.1.state_provenance = aid at hAl
  generalize Equiv.Bridge.VState.allocStack _ aid addr _ = σ1 at hAl
  let pv : dvalue := DVALUE_Base (DVALUE_Pointer (addr, some [aid]))
  let s1 := withLocals (σ1, s.2) (Maps.add aId pv (locals s))
  have hrunA : RunsTo F (denote_instr ((IId aId, INSTR_Alloca arr8 [InboundsReach.al4]), md1) x.top.va) s () s1 :=
    RunHypF3Reach.alloca_step F aId arr8 [InboundsReach.al4] md1 x.top.va rfl s σ1 pv hAl
  have hlp : Maps.lookup aId (locals s1) = some pv := Equiv.Sim.RMLaw.lookup_add_eq _ _ _
  let le : LogE := ⟨addr, 1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp arr8,
    declAlign arr8 [InboundsReach.al4]⟩
  let log1 : N → Option LogE := fun a => if a = aid then some le else x.log a
  have st1 := F6Mutations.vstep6_instr (q := lower oobP) x.top _ cX x.callers s s1 x.log log1
    hxc rfl hrunA ⟨1, pv, addr, aid, rfl, hlp, rfl, rfl⟩ ⟨rfl, rfl⟩ rfl
  -- `ptrtoint`
  obtain ⟨i, r2, hi⟩ := ptrtoint_local_val F xaId aId md2 x.top.va s1 _ hlp
  let s2 := withLocals s1 (Maps.add xaId (DVALUE_Base (DVALUE_I 64 i)) (locals s1))
  have st2 := F6Mutations.vstep6_instr (q := lower oobP) { x.top with code := cX } _ cY x.callers s1 s2
    log1 log1 rfl rfl r2 rfl ⟨rfl, rfl⟩ rfl
  -- `add`
  obtain ⟨j, hj, hjv⟩ := F6Mutations.add64_val (locals s2) xaId n2 i (Equiv.Sim.RMLaw.lookup_add_eq _ _ _)
  let s3 := withLocals s2 (Maps.add yId (DVALUE_Base (DVALUE_I 64 j)) (locals s2))
  have r3 : RunsTo F (denote_instr ((IId yId, INSTR_Op (OP_IBinop (ibinop.Add false false) i64T
      (EXP_Ident (ID_Local xaId)) (EXP_Integer n2))), md3) x.top.va) s2 () s3 :=
    fun r _ k => VRun_instr_op r _ _ _ _ k s2 _ hj
  have st3 := F6Mutations.vstep6_instr (q := lower oobP) { x.top with code := cY } _ cR x.callers s2 s3
    log1 log1 rfl rfl r3 rfl ⟨rfl, rfl⟩ rfl
  -- `inttoptr`
  let pw : dvalue := DVALUE_Base (DVALUE_Pointer (dvalue_base_int_unsigned (DVALUE_I 64 j), none))
  let s4 := withLocals s3 (Maps.add rId pw (locals s3))
  have st4 := F6Mutations.vstep6_instr (q := lower oobP) { x.top with code := cR } _ cG x.callers s3 s4
    log1 log1 rfl rfl (F6Mutations.inttoptr_step F rId (EXP_Ident (ID_Local yId)) md4 x.top.va s3 j
      (Equiv.Sim.RMLaw.lookup_add_eq _ _ _)) rfl ⟨rfl, rfl⟩ rfl
  have hR4 : Reach6 oobP F ⟨{ x.top with code := cG }, x.callers, s4, log1⟩ :=
    F6Mutations.Reach6.steps hR (.step st1 (.step st2 (.step st3 (.step st4 (.refl _)))))
  -- the `inbounds` gep on the wildcard base
  have hc2 : (Vellvm.Numeric.Integers.unsigned 64 (Vellvm.Numeric.Integers.repr 64
      (Vellvm.Semantics.Attributes.denote_int_syntax n2))).toInt = 2 := by decide +kernel
  have hok : RunHypF3Examples.stepsOk (Vellvm.Semantics.Operations.Gep.gep_steps i8T [dv16]) = true := by
    decide +kernel
  refine ⟨F, _, hR4, gId, _, i8T, ptrT, EXP_Ident (ID_Local rId), _, md5, c,
    dvalue_base_int_unsigned (DVALUE_I 64 j), [dv16], _, rfl, rfl, ?_, ?_, rfl, ?_,
    RunHypF3Examples.eq_stepsOf hok, by decide +kernel⟩
  · intro T O r _ k
    exact VRun_atom r _ _ k _ pw (Equiv.Sim.RMLaw.lookup_add_eq _ _ _)
  · rw [hjv, hi, hc2]
    have hm : addr.toInt % 2^64 = addr.toInt := Int.emod_eq_of_lt (by omega) (by omega)
    dsimp only
    rw [hm]
    omega
  · intro ie w hm
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    intro T O r _ k
    exact VRun_atom r _ _ k _ _ (atom_c16 _)

/-- **`prv_gep_inbounds_oob.ll` fails `NoInboundsWild`.** -/
theorem not_noInboundsWild_oob : ¬ NoInboundsWild oobP := fun h =>
  let ⟨F, x, hR, hB⟩ := oob_reach_bad
  h F x hR hB

/-- Its one `inttoptr` puts it outside F6a. -/
theorem noIntToPtr_oob : noIntToPtr oobP = false := by decide +kernel

theorem not_inF6a_oob : ¬ InF6a oobP := fun h => by
  have := h.2
  rw [noIntToPtr_oob] at this
  cases this

/-- **`InF6a` is load-bearing in `noInboundsWild_of_F6a_stmt`**: with `InF6` in its place (that is,
without `noIntToPtr`), the statement fails at `prv_gep_inbounds_oob.ll`, which is in F6 with
`CorrP`. -/
theorem inF6a_load_bearing : ¬ ∀ (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module),
    Equiv.Fragment.InF6 p → CorrP p m → NoInboundsWild p := fun h =>
  not_noInboundsWild_oob (h oobP oobM Equiv.Examples.P3dF6.inF6_s0_provenance_prv_gep_inbounds_oob
    Equiv.Examples.P3dF6.corrP_s0_provenance_prv_gep_inbounds_oob)

end Equiv.Whole.F6NoInbReachedExamples
