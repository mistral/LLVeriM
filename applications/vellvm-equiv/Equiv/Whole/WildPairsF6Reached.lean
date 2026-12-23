import Equiv.Whole.F6Mutations
import Equiv.Whole.WildPairsF6

/-!
# Rule 6 for the pairing clause at a reached `inttoptr`

`WildPairsF6`'s rule-6 lemmas are about leaves. This file states the clause on a position that
Vellvm's run really reaches. The program is `wild_inside.ll`:

```
%a = ptrtoint ptr @g4 to i64
%b = add i64 %a, 4
%p = inttoptr i64 %b to ptr
%v = load i32, ptr %p
```

After the three steps, Vellvm's `%p` is the wildcard pointer `(A, none)`. LLVM2Lean's level for `%p`
holds a `.noprov` (`PtrRel.noprovWild`). Only the Vellvm side is reached here: the `.noprov` is the
unstamped `.noprov (ofInt A) res sole` that `PtrRel` relates.

* `reach6_main0_entry_empty`, `wild_g_reach_locals`: copies of the lemmas of the same names
  (`PtrOpI2PReachedF6`, which is not in this stack). They
  are `F6Mutations.wild_g_reach` with the locals exposed.
* `wi_pairs_reached` (**instance** and **mutations**): at that position, with `%p` at level 0,
  - `EnvRel6 true` holds against `.noprov` (`noprovWild`);
  - against the null block's `.val` (`PtrRel.nullBlockWild`), `EnvRel` holds but `EnvRel6 true`
    fails, so the clause excludes a cross pair that `EnvRel` admits at a reached state.

The position is also `F6.BadWild` (`F6Mutations.wild_inside_reach_bad`).
-/

namespace Equiv.Whole.WildPairsF6.Reached
open ITree Equiv Equiv.Corr Equiv.Whole Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.Denotation Vellvm.Semantics.InterpretationStack
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.TopLevel Vellvm.Syntax.RawIdMaps
open Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.F6 Equiv.Whole.F6Corpus Equiv.Whole.F6Mutations
open Equiv.Whole.GlueF4 (GenvPin)
open Equiv.Bridge (PtrMap PtrRel ValRel TyRel)
open Equiv.Whole.WildPairsF6 (WildPairs6 WildPairV WildPair EnvRel6)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false

/-- **`@main`'s entry, with its locals and log**: `F6Mutations.reach6_main0_entry`'s construction,
which also gives that the locals (`callStV _ _ []`) and the alloca log are empty. -/
theorem reach6_main0_entry_empty (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module)
    (df : definition dtyp (cfg dtyp)) (b0 : block dtyp)
    (hM : Equiv.Ops.MemInvInitF4.ModF4 (lower p) m) (hba : mcfg_block_addresses (lower p) = [])
    (hni : ∀ d ∈ (lower p).m_definitions,
      Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name (df_prototype d)) = false)
    (hal : ∀ g ∈ (lower p).m_globals, g.g_alias = false)
    (hv : ∀ g ∈ (lower p).m_globals, dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false)
    (hmain : df ∈ (lower p).m_definitions) (hn : dc_name (df_prototype df) = Name (string.ofString "main"))
    (hargs : df_args df = [])
    (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0) :
    ∃ F x, Reach6 p F x ∧ x.top.code = b0.blk_code ∧ GenvPin (lower p) x.st ∧ (∀ aid, x.log aid = none) ∧
      ∀ y, Maps.lookup y (locals x.st) = none := by
  obtain ⟨F, fv, s0, h1, hfv, -, -, -, hV, hnull_, htab_, hlib_, -⟩ :=
    Equiv.Ops.MemInvInitF4.interpreter_main_entry_F4_pre (link_all [p] []) (lower p) df rfl hba
      hM.nodup hni hal hv Equiv.Ops.GInitF4.iniOf
      (Equiv.Ops.GInitF4.ginit_iniOf hM.globals hM.ok) hmain hn
  obtain ⟨σ1, va, hal', σ2, hst, -⟩ := va_ok
    (mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance) (Z.ofInt 8, some [N.ofNat 1])
    s0.1.state_memory_stack.Memory_stack_frame_stack initial_frame rfl
  have hrv : runV p = interpreter [string.ofString "todo"] (link_all [p] []) :=
    congrArg (fun a => interpreter [a] (link_all [p] [])) (by decide +kernel)
  have hcomb : combine_lists_varargs (df_args df) (mainArgs (Z.ofInt 8, some [N.ofNat 1])) =
      Vellvm.Semantics.EOU.raise_ret ([], mainArgs (Z.ofInt 8, some [N.ofNat 1])) := by
    rw [hargs]; rfl
  let x0 : VPos := ⟨entryFrm df b0 (some va), [], callStV s0 σ2 [], fun _ => none⟩
  have he : VMainEntry (lower p) F fv (mainArgs (Z.ofInt 8, some [N.ofNat 1])) s0 x0 :=
    ⟨df, b0, [], mainArgs (Z.ofInt 8, some [N.ofNat 1]), σ1, σ2, va, hmain, hn, hfv, hb0, hcomb,
      hal', hst, rfl⟩
  have hG : GenvPin (lower p) s0 := Equiv.Whole.GlueF4.genvPin_F4 hM hba hV
  have hR : Reach6 p F x0 :=
    ⟨fv, _, s0, x0, hrv ▸ h1, he, .refl _, .inr ⟨Equiv.Whole.GlueF4.entryPin4_F4 hM hba hV, hV⟩, hG,
      ⟨_, rfl⟩, hV, ⟨hnull_, htab_⟩, hlib_, rfl⟩
  exact ⟨F, x0, hR, rfl, hG, fun _ => rfl, fun _ => rfl⟩

/-- **`inttoptr (ptrtoint @g + n)` reached, with the locals exposed** (`F6Mutations.wild_g_reach`'s
three steps from `reach6_main0_entry_empty`): the `load` is at the head, `%p` evaluates to the
wildcard-provenance pointer `(A, none)` and is bound to it, every other local is an `i64`, and the
alloca log is empty. -/
theorem wild_g_reach_locals (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module)
    (df : definition dtyp (cfg dtyp)) (b0 : block dtyp)
    (hM : Equiv.Ops.MemInvInitF4.ModF4 (lower p) m) (hba : mcfg_block_addresses (lower p) = [])
    (hni : ∀ d ∈ (lower p).m_definitions,
      Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name (df_prototype d)) = false)
    (hal : ∀ g ∈ (lower p).m_globals, g.g_alias = false)
    (hv : ∀ g ∈ (lower p).m_globals, dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false)
    (hmain : df ∈ (lower p).m_definitions) (hn : dc_name (df_prototype df) = Name (string.ofString "main"))
    (hargs : df_args df = [])
    (hb0 : RM.find (init (df_instrs df)) (ocfg_map (blks (df_instrs df))) = some b0)
    (g : global dtyp) (hg : g ∈ (lower p).m_globals)
    (aId bId pId vId : raw_id) (n : int_syntax) (dt : dtyp) (anns : List (annotation dtyp))
    (md1 md2 md3 md4 : List (metadata dtyp)) (c : code dtyp)
    (hcode : b0.blk_code =
      ((IId aId, INSTR_Op (OP_Conversion (CONV_Impure Ptrtoint) (DTYPE_Base DTYPE_Pointer)
        (EXP_Ident (ID_Global g.g_ident)) (DTYPE_Base (DTYPE_I 64)))), md1) ::
      ((IId bId, INSTR_Op (OP_IBinop (ibinop.Add false false) (DTYPE_Base (DTYPE_I 64))
        (EXP_Ident (ID_Local aId)) (EXP_Integer n))), md2) ::
      ((IId pId, INSTR_Op (OP_Conversion (CONV_Impure Inttoptr) (DTYPE_Base (DTYPE_I 64))
        (EXP_Ident (ID_Local bId)) (DTYPE_Base DTYPE_Pointer))), md3) ::
      ((IId vId, INSTR_Load dt (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local pId)) anns), md4) :: c) :
    ∃ (F : FTab) (x : VPos) (A : Z), Reach6 p F x ∧
      x.top.code = ((IId vId, INSTR_Load dt (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local pId)) anns), md4) :: c ∧
      EvalTo F (some (DTYPE_Base DTYPE_Pointer)) (EXP_Ident (ID_Local pId)) x.st (DVALUE_Base (DVALUE_Pointer (A, none))) ∧
      Maps.lookup pId (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (A, none))) ∧
      (∀ y v, Maps.lookup y (locals x.st) = some v →
        (∃ i, v = DVALUE_Base (DVALUE_I 64 i)) ∨ v = DVALUE_Base (DVALUE_Pointer (A, none))) ∧
      (∀ aid, x.log aid = none) := by
  obtain ⟨F, x, hR, hx, hG, hlog, hL0⟩ :=
    reach6_main0_entry_empty p m df b0 hM hba hni hal hv hmain hn hargs hb0
  obtain ⟨ga, gaid, hl, -, -⟩ := hG g hg
  -- ptrtoint
  obtain ⟨i, r1, -⟩ := ptrtoint_step F aId g.g_ident md1 x.top.va x.st _ hl
  let c2 := ((IId bId, INSTR_Op (OP_IBinop (ibinop.Add false false) (DTYPE_Base (DTYPE_I 64))
        (EXP_Ident (ID_Local aId)) (EXP_Integer n))), md2) ::
      ((IId pId, INSTR_Op (OP_Conversion (CONV_Impure Inttoptr) (DTYPE_Base (DTYPE_I 64))
        (EXP_Ident (ID_Local bId)) (DTYPE_Base DTYPE_Pointer))), md3) ::
      ((IId vId, INSTR_Load dt (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local pId)) anns), md4) :: c
  let s1 := withLocals x.st (Maps.add aId (DVALUE_Base (DVALUE_I 64 i)) (locals x.st))
  have st1 := vstep6_instr (q := lower p) x.top _ c2 x.callers x.st s1 x.log x.log
    (by rw [hx, hcode]) rfl r1 rfl ⟨rfl, rfl⟩ rfl
  -- add
  obtain ⟨j, hj, -⟩ := add64_val (locals s1) aId n i (Equiv.Sim.RMLaw.lookup_add_eq _ _ _)
  let c3 := ((IId pId, INSTR_Op (OP_Conversion (CONV_Impure Inttoptr) (DTYPE_Base (DTYPE_I 64))
        (EXP_Ident (ID_Local bId)) (DTYPE_Base DTYPE_Pointer))), md3) ::
      ((IId vId, INSTR_Load dt (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local pId)) anns), md4) :: c
  let s2 := withLocals s1 (Maps.add bId (DVALUE_Base (DVALUE_I 64 j)) (locals s1))
  have r2 : RunsTo F (denote_instr ((IId bId, INSTR_Op (OP_IBinop (ibinop.Add false false)
      (DTYPE_Base (DTYPE_I 64)) (EXP_Ident (ID_Local aId)) (EXP_Integer n))), md2) x.top.va) s1 () s2 :=
    fun r _ k => VRun_instr_op r _ _ _ _ k s1 _ hj
  have st2 := vstep6_instr (q := lower p) { x.top with code := c2 } _ c3 x.callers s1 s2 x.log x.log
    rfl rfl r2 rfl ⟨rfl, rfl⟩ rfl
  -- inttoptr
  let cL := ((IId vId, INSTR_Load dt (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local pId)) anns), md4) :: c
  let A : Z := dvalue_base_int_unsigned (DVALUE_I 64 j)
  let pv : dvalue := DVALUE_Base (DVALUE_Pointer (A, none))
  let s3 := withLocals s2 (Maps.add pId pv (locals s2))
  have st3 := vstep6_instr (q := lower p) { x.top with code := c3 } _ cL x.callers s2 s3 x.log x.log
    rfl rfl (inttoptr_step F pId (EXP_Ident (ID_Local bId)) md3 x.top.va s2 j
      (Equiv.Sim.RMLaw.lookup_add_eq _ _ _)) rfl ⟨rfl, rfl⟩ rfl
  have hR3 : Reach6 p F ⟨{ x.top with code := cL }, x.callers, s3, x.log⟩ :=
    Reach6.steps hR (.step st1 (.step st2 (.step st3 (.refl _))))
  have hpv : Maps.lookup pId (locals s3) = some pv := Equiv.Sim.RMLaw.lookup_add_eq _ _ _
  refine ⟨F, _, A, hR3, rfl, ?_, hpv, ?_, hlog⟩
  · intro T O r _ k
    exact VRun_atom r _ _ k _ pv hpv
  · intro y v hy
    change Maps.lookup y (Maps.add pId pv (Maps.add bId (DVALUE_Base (DVALUE_I 64 j))
      (Maps.add aId (DVALUE_Base (DVALUE_I 64 i)) (locals x.st)))) = some v at hy
    simp only [Equiv.Sim.RMLaw.lookup_add, hL0] at hy
    split at hy
    · exact .inr (Option.some.inj hy).symm
    split at hy
    · exact .inl ⟨j, (Option.some.inj hy).symm⟩
    split at hy
    · exact .inl ⟨i, (Option.some.inj hy).symm⟩
    · cases hy

/-- `EnvRel` at the one-level scope `[some pId]` holding a `ptr` whose Vellvm value is `pId`'s. -/
theorem envRel_one {ι : PtrMap} {l : Vellvm.Semantics.Handlers.Local.local_env} {pId : raw_id}
    {pv : Equiv.Bridge.VPtr} {q : LLVM2Lean.IR.PPtr}
    (hl : Maps.lookup pId l = some (DVALUE_Base (DVALUE_Pointer pv))) (h : PtrRel ι pv q) :
    Equiv.Sim.Instr.EnvRel ι [some pId] #[.ptr 0] l #[.ptr q] := by
  refine ⟨rfl, rfl, fun lvl y hy => ?_⟩
  match lvl, hy with
  | 0, hy =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hy
    subst hy
    exact ⟨_, _, .ptr 0, hl, rfl, rfl, _, .ptr, .ptr _ _ h⟩

/-- `WildPairs6` at the one-level scope `[some pId]` is `WildPair` of `pId`'s pointer. -/
theorem wildPairs6_one_iff {l : Vellvm.Semantics.Handlers.Local.local_env} {pId : raw_id}
    {pv : Equiv.Bridge.VPtr} {q : LLVM2Lean.IR.PPtr}
    (hl : Maps.lookup pId l = some (DVALUE_Base (DVALUE_Pointer pv))) :
    WildPairs6 [some pId] l #[.ptr q] ↔ WildPair pv q := by
  constructor
  · intro h
    exact h 0 pId _ _ rfl hl rfl
  · intro h lvl y dv w hy hy' hw
    match lvl, hy, hw with
    | 0, hy, hw =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hy
      subst hy
      obtain rfl : LLVM2Lean.IR.Val.ptr q = w := Option.some.inj hw
      rw [hl] at hy'
      cases hy'
      exact h

set_option maxRecDepth 100000 in
/-- **Rule 6 at a reached `inttoptr`** (`wild_inside.ll`): at the `load` after
`%p = inttoptr (ptrtoint @g4 + 4)`, with `%p` at level 0,
* **instance**: `%p = (A, none)` against `.noprov` (`noprovWild`) is in `EnvRel6 true`;
* **mutation**: against the null block (`nullBlockWild`) it is in `EnvRel` but not in `EnvRel6 true`.
-/
theorem wi_pairs_reached : ∃ (F : FTab) (x : VPos) (pId : raw_id) (A : Z), Reach6 wild_insideP F x ∧
    BadWild F x ∧
    Maps.lookup pId (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (A, none))) ∧
    ∀ (ι : PtrMap) (res : Option LLVM2Lean.IR.Ptr) (sole : Bool),
      EnvRel6 true ι [some pId] #[.ptr 0] (locals x.st)
          #[.ptr (.noprov (BitVec.ofInt 64 A.toInt) res sole)] ∧
        Equiv.Sim.Instr.EnvRel ι [some pId] #[.ptr 0] (locals x.st)
          #[.ptr (.val ⟨0, BitVec.ofInt 64 A.toInt, []⟩)] ∧
        ¬ EnvRel6 true ι [some pId] #[.ptr 0] (locals x.st)
          #[.ptr (.val ⟨0, BitVec.ofInt 64 A.toInt, []⟩)] := by
  obtain ⟨hg, hdf, hfind, hargs, aId, bId, pId, vId, anns, md1, md2, md3, md4, c, hcode⟩ := wi_facts
  obtain ⟨F, x, A, hR, hx, hev, hl, -, -⟩ :=
    wild_g_reach_locals wild_insideP wild_insideM wiDf wiB0 modF4_wi
    (by rw [lower_wild_inside]; decide +kernel) (by rw [lower_wild_inside]; decide +kernel)
    (by rw [lower_wild_inside]; decide +kernel) (by rw [lower_wild_inside]; decide +kernel)
    (by rw [lower_wild_inside, hdf]; exact List.mem_singleton_self _)
    (by rw [Equiv.Sim.VMainF1.main_str]; unfold wiDf wild_insideV; rfl) hargs hfind
    wiG (by rw [lower_wild_inside]; exact hg) aId bId pId vId _ _ anns md1 md2 md3 md4 c hcode
  refine ⟨F, x, pId, A, hR, badWild_load F x vId pId _ anns md4 c (A, none) hx hev rfl, hl,
    fun ι res sole => ⟨⟨envRel_one hl (.noprovWild A res sole), (wildPairs6_one_iff hl).2 ?_⟩,
      envRel_one hl (.nullBlockWild A), fun h => ?_⟩⟩
  · simp [WildPair]
  · have := (wildPairs6_one_iff hl).1 h.2
    simp [WildPair] at this

end Equiv.Whole.WildPairsF6.Reached
