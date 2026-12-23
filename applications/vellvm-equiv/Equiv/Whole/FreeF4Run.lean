import Equiv.Whole.FreeF4Examples
import Equiv.Ops.MemInvInitF4V
import Equiv.Sim.VVarargs
import Equiv.Sim.Call
import Equiv.Ops.MemInvInitMain
import Equiv.Ops.MemHeap
import Equiv.Ops.GInitF4
import Equiv.Ops.MainEntryF4Main
import Equiv.Ops.MemFrames
import Equiv.Bridge.MemHeapLemmas

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Semantics.EOU
open Vellvm.Syntax.TypToDtyp Vellvm.Syntax.RawIdMaps
open Equiv Equiv.Corr Equiv.Whole
open Equiv.Sim Equiv.Sim.VInstr Equiv.Sim.Call Equiv.Whole.RunHypF3
attribute [local instance] IPZ IPZTheory
set_option autoImplicit false
namespace Equiv.Whole.FreeF4Examples
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Handlers.Memory (memM_interp)
open Vellvm.Semantics.Interfaces.Memory
attribute [local instance] Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- **A memory-intrinsic call instruction runs** (`RunsTo`): the call of `@s`, an intrinsic of a
`MemFam` family, with no attributes, whose handler returns `v` in `σ'`, goes to `σ'` with `v`
written to the instruction's local. -/
theorem runsTo_intrCall (F : FTab) (id : instr_id) (dt : dtyp) (s : string)
    (args : List ((dtyp × exp dtyp) × List param_attr)) (md : List (metadata dtyp))
    (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr)
    (fam : Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_family)
    (hint : Vellvm.Semantics.IntrinsicsDefinitions.lookup_intrinsic s = some fam) (hfam : MemFam fam)
    (hpa : args.all (fun p => p.2.isEmpty) = true) (hmd : metadata_range md = none)
    (st : FusedS) (dvs : List dvalue)
    (hdvs : args.mapM (fun p => atomVal (locals st) (some p.1.1) p.1.2) = some dvs)
    (σ' : Equiv.Bridge.VState) (v : dvalue)
    (h : Equiv.Ops.runMemE (handle_intrinsicM (Intrinsic dt s (callArgs args dvs) va)) st.1 =
      .raise_ret (σ', .inr v)) :
    RunsTo F (denote_instr ((id, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name s))) args [] []), md) va)
      st () (callWrite id v (σ', st.2)) := by
  intro T O r _ k
  have hfa : ann_fun_attributes ([] : List (annotation dtyp)) = [] := rfl
  have e1 : TauTo (r.run (ITree.bind (denote_instr ((id, INSTR_Call (dt, .EXP_Ident (.ID_Global (.Name s)))
        args [] []), md) va) k) st)
      (r.run (Vis (intrE (Intrinsic dt s (callArgs args dvs) va))
        (fun y => ITree.bind (callPost id dt [] md y) k)) st) := by
    simp only [denote_instr, operand_bundles_nil, Vellvm.Semantics.IntrinsicsDefinitions.intrinsic_exp, hint,
      ITree.bind_eq, bind_bind, bind_ret_l, hfa, check_call_return_args]
    refine (VRun_call_args r _ args hpa _ st dvs hdvs).trans ?_
    simp only [intrinsic, ITree.trigger, bind_vis, bind_ret_l]
    refine .of_eq ?_
    simp only [callPost, hfa, bind_bind, intrE]
    congr 2; funext y; congr 1; funext res
    cases res <;> cases id <;> rfl
  refine e1.trans ?_
  refine (r.intr _ _ _ va fam hint hfam _ st σ' (.inr v) (by rw [Equiv.Ops.memM_interp_eq_runMemE, h]; rfl)).trans ?_
  exact VRun_call_post r id dt [] md hfa rfl hmd k _ v


abbrev i64 : dtyp := DTYPE_Base (DTYPE_I 64)
abbrev ptrT : dtyp := DTYPE_Base DTYPE_Pointer

/-- `malloc(n)` as an intrinsic event: a fresh block of `n` poison bytes at `next_key_with_alignment`
(`handle_intrinsicM`'s `Intr_malloc` arm, `runMemE_malloc_bytes`). -/
theorem intr_malloc_run (dt t : dtyp) (sz : positive) (x : Vellvm.Numeric.Integers.bit_int sz) (va)
    (σ : Equiv.Bridge.VState) :
    Equiv.Ops.runMemE (handle_intrinsicM (Intrinsic dt (string% "malloc") [(t, DVALUE_Base (DVALUE_I sz x))] va)) σ =
      let aid := Vellvm.Semantics.Interfaces.Provenance.next_provenance σ.state_provenance
      let addr := Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
        σ.state_memory_stack.Memory_stack_memory 8
      .raise_ret (Equiv.Bridge.VState.allocHeap { σ with state_provenance := aid } aid addr
        (generate_num_poison_bytes (Z.to_N (Vellvm.Numeric.Integers.unsigned sz x))),
        .inr (DVALUE_Base (DVALUE_Pointer (addr, some [aid])))) := by
  simp only [handle_intrinsicM, Equiv.Sim.memS_bind_eq, Equiv.Ops.runMemE_bind, Equiv.Ops.runMemE_lift,
    Equiv.Ops.heap_names_intrinsic.1]
  have : Vellvm.Utils.ListUtil.map_monad Vellvm.Semantics.DynamicValues.dvalue_to_dvalue_base
      (List.map Prod.snd [(t, DVALUE_Base (DVALUE_I sz x))]) = .raise_ret [DVALUE_I sz x] := rfl
  rw [this]
  show (Equiv.Ops.runMemE (handle_malloc [DVALUE_I sz x] 8) σ >>= _) = _
  rw [Equiv.Ops.handle_malloc_I, Equiv.Ops.runMemE_malloc_bytes]
  rfl

/-- `free(p)` as an intrinsic event, at a heap root `addr ≠ 0` with pointers `blk`. -/
theorem intr_free_run (dt t : dtyp) (addr : Z) (pr) (va) (σ : Equiv.Bridge.VState) (h0 : addr.toInt ≠ 0) (blk)
    (hl : Vellvm.Utils.IntMaps.lookup addr (Equiv.Ops.heapV σ) = some blk) :
    Equiv.Ops.runMemE (handle_intrinsicM (Intrinsic dt (string% "free") [(t, DVALUE_Base (DVALUE_Pointer (addr, pr)))] va)) σ =
      .raise_ret (Equiv.Ops.VState.freeHeap σ addr blk, .inr (DVALUE_Base DVALUE_None)) := by
  simp only [handle_intrinsicM, Equiv.Sim.memS_bind_eq, Equiv.Ops.runMemE_bind, Equiv.Ops.runMemE_lift,
    Equiv.Ops.heap_names_intrinsic.2.1]
  have : Vellvm.Utils.ListUtil.map_monad Vellvm.Semantics.DynamicValues.dvalue_to_dvalue_base
      (List.map Prod.snd [(t, DVALUE_Base (DVALUE_Pointer (addr, pr)))]) = .raise_ret [DVALUE_Pointer (addr, pr)] := rfl
  rw [this]
  show (Equiv.Ops.runMemE (handle_free [DVALUE_Pointer (addr, pr)]) σ >>= _) = _
  rw [Equiv.Ops.runMemE_free_some σ addr pr h0 blk hl]
  rfl


/-! ## `dfree_direct.ll`'s run -/

def dfreeDf : definition dtyp (cfg dtyp) := dfreeV.m_definitions[0]!
def dfreeB0 : block dtyp := (blks (df_instrs dfreeDf))[0]!
abbrev pId : raw_id := Name (string% "p")
abbrev qId : raw_id := Name (string% "q")
abbrev mallocE : exp dtyp := EXP_Ident (ID_Global (Name (string% "malloc")))
abbrev freeE : exp dtyp := EXP_Ident (ID_Global (Name (string% "free")))
abbrev c16 : exp dtyp :=
  EXP_Integer (Number.signed_int.IntDecimal (Decimal.signed_int.Pos (Decimal.uint.D1 (Decimal.uint.D6 Decimal.uint.Nil))))
abbrev mallocI (x : raw_id) (m : List (metadata dtyp)) : VInstrT :=
  ((IId x, INSTR_Call (ptrT, mallocE) [((i64, c16), [])] [] []), m)
abbrev freeI (n : int_ast) (m : List (metadata dtyp)) : VInstrT :=
  ((IVoid n, INSTR_Call (DTYPE_Base DTYPE_Void, freeE) [((ptrT, EXP_Ident (ID_Local pId)), [])] [] []), m)

set_option maxRecDepth 10000 in
theorem dfree_defs : dfreeV.m_definitions = [dfreeDf] := by unfold dfreeDf dfreeV; rfl
set_option maxRecDepth 10000 in
theorem dfree_globs : dfreeV.m_globals = [] := by unfold dfreeV; rfl
set_option maxRecDepth 10000 in
theorem dfree_facts : RM.find (init (df_instrs dfreeDf)) (ocfg_map (blks (df_instrs dfreeDf))) = some dfreeB0 ∧
    (df_args dfreeDf).length = 0 := ⟨rfl, rfl⟩
set_option maxRecDepth 10000 in
theorem dfree_code : ∃ m1 m2 m3 m4 c, dfreeB0.blk_code =
    mallocI pId m1 :: freeI 0 m2 :: mallocI qId m3 :: freeI 1 m4 :: c ∧
    metadata_range m1 = none ∧ metadata_range m2 = none ∧ metadata_range m3 = none ∧
    metadata_range m4 = none := by
  refine ⟨_, _, _, _, _, rfl, ?_, ?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem hba_dfree : mcfg_block_addresses (lower dfreeP) = [] := by rw [lower_dfree]; decide +kernel

set_option maxRecDepth 100000 in
theorem modF4_dfree : Equiv.Ops.MemInvInitF4.ModF4 (lower dfreeP) dfreeM where
  globals := lower_dfree ▸ Equiv.Corr.globals?_sound (by decide +kernel)
  ok := by rw [lower_dfree]; decide +kernel
  nodup := by rw [lower_dfree]; decide +kernel
  noKernel := by decide +kernel

abbrev dv16 : dvalue := DVALUE_Base (DVALUE_I 64 (Integers.repr 64 16))
theorem atom_c16 (l : Vellvm.Semantics.Handlers.Local.local_env) : atomVal l (some i64) c16 = some dv16 := by with_unfolding_all rfl
theorem bytes16_pos :
    0 < (generate_num_poison_bytes (Z.to_N (Integers.unsigned 64 (Integers.repr 64 16)))).length := by
  rw [Equiv.Ops.generate_num_poison_bytes_eq, List.length_replicate]; with_unfolding_all decide

abbrev bytes16 : List Vellvm.Semantics.MemoryBytes.memory_byte :=
  generate_num_poison_bytes (Z.to_N (Integers.unsigned 64 (Integers.repr 64 16)))

/-- The state after `%x = malloc(16)` at `st`: a block at `nk st` with the fresh id `np st`. -/
abbrev nk (st : FusedS) : Z :=
  Vellvm.Semantics.Handlers.Memory.next_key_with_alignment st.1.state_memory_stack.Memory_stack_memory 8
abbrev np (st : FusedS) : N := Vellvm.Semantics.Interfaces.Provenance.next_provenance st.1.state_provenance
abbrev mallocSt (st : FusedS) (x : raw_id) : FusedS :=
  callWrite (IId x) (DVALUE_Base (DVALUE_Pointer (nk st, some [np st])))
    (Equiv.Bridge.VState.allocHeap { st.1 with state_provenance := np st } (np st) (nk st) bytes16, st.2)

/-- A `malloc(16)` step of `dfree_direct.ll`'s `@main`. -/
theorem malloc_step (F : FTab) (x : raw_id) (m : List (metadata dtyp)) (hm : metadata_range m = none)
    (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr) (st : FusedS) :
    RunsTo F (denote_instr (mallocI x m) va) st () (mallocSt st x) :=
  runsTo_intrCall F (IId x) ptrT (string% "malloc") [((i64, c16), [])] m va .Intr_malloc
    Equiv.Ops.heap_names_intrinsic.1 (.inr (.inr (.inr (.inl rfl)))) rfl hm st [dv16]
    (by simp only [List.mapM_cons, List.mapM_nil, atom_c16]; rfl) _ _ (intr_malloc_run _ _ _ _ _ _)

/-- A `free(%p)` step, at a heap root. -/
theorem free_step (F : FTab) (n : int_ast) (m : List (metadata dtyp)) (hm : metadata_range m = none)
    (va : Option Vellvm.Semantics.Interfaces.Pointer.ptr) (st : FusedS) (addr : Z) (pr)
    (hp : Maps.lookup pId (locals st) = some (DVALUE_Base (DVALUE_Pointer (addr, pr))))
    (h0 : addr.toInt ≠ 0) (blk) (hl : Vellvm.Utils.IntMaps.lookup addr (Equiv.Ops.heapV st.1) = some blk) :
    RunsTo F (denote_instr (freeI n m) va) st () (Equiv.Ops.VState.freeHeap st.1 addr blk, st.2) :=
  runsTo_intrCall F (IVoid n) (DTYPE_Base DTYPE_Void) (string% "free") [((ptrT, EXP_Ident (ID_Local pId)), [])] m va
    .Intr_free Equiv.Ops.heap_names_intrinsic.2.1 (.inr (.inr (.inr (.inr rfl)))) rfl hm st
    [DVALUE_Base (DVALUE_Pointer (addr, pr))]
    (by simp only [List.mapM_cons, List.mapM_nil, atomVal, hp]; rfl) _ _
    (intr_free_run _ _ addr pr va st.1 h0 blk hl)


abbrev ptrv (a : Z) (i : N) : dvalue := DVALUE_Base (DVALUE_Pointer (a, some [i]))

/-- The log after a `malloc` step (`logAfterLib`'s `malloc` arm). -/
theorem logAfter_malloc (F : FTab) (x : raw_id) (m : List (metadata dtyp)) (s s' : FusedS)
    (log : N → Option LogE) (base : Z) (aid : N) (hx : Maps.lookup x (locals s') = some (ptrv base aid)) :
    GlueF4.logAfterLib F (mallocI x m) s s' log
      (fun a => if a = aid then some ⟨base, Z.to_N (dvalue_base_int_unsigned (DVALUE_I 64 (Integers.repr 64 16))),
        GlueF4.mallocAlign⟩ else log a) := by
  have hM : GlueF4.isMallocExp mallocE = true := by decide +kernel
  unfold GlueF4.logAfterLib
  simp only
  rw [if_pos hM]
  exact ⟨dv16, _, _, base, aid, fun r _ k => VRun_atom r _ _ k _ _ (atom_c16 _), rfl, hx, rfl, rfl⟩

/-- The log is unchanged by a `free` step. -/
theorem logAfter_free (F : FTab) (n : int_ast) (m : List (metadata dtyp)) (s s' : FusedS)
    (log : N → Option LogE) : GlueF4.logAfterLib F (freeI n m) s s' log log := rfl

theorem locals_callWrite_IId (x : raw_id) (v : dvalue) (st : FusedS) :
    locals (callWrite (IId x) v st) = Maps.add x v (locals st) := rfl

theorem locals_pair (σ : Equiv.Bridge.VState) (st : FusedS) : locals (σ, st.2) = locals st := rfl

theorem lookup_mallocSt_ne (st : FusedS) {x y : raw_id} (h : x ≠ y) :
    Maps.lookup y (locals (mallocSt st x)) = Maps.lookup y (locals st) := by
  unfold mallocSt
  rw [locals_callWrite_IId, locals_pair]
  exact RMLaw.lookup_add_ne _ _ h

theorem qId_ne_pId : qId ≠ pId := by decide +kernel

/-- The pointers of `p`'s heap root after `%p = malloc(16)`. -/
abbrev blk1 (st0 : FusedS) : List Equiv.Bridge.VPtr :=
  (Equiv.Bridge.allocPtrs (np st0) (nk st0) bytes16.length).reverse ++
    (Vellvm.Utils.IntMaps.lookup (nk st0) (Equiv.Ops.heapV st0.1)).getD []

/-- The state after `%p = malloc(16); free(%p)`. -/
abbrev st2 (st0 : FusedS) : FusedS :=
  (Equiv.Ops.VState.freeHeap (mallocSt st0 pId).1 (nk st0) (blk1 st0), (mallocSt st0 pId).2)

/-- **`p`'s stale pointer is no live heap start** after `malloc p; free p; malloc q`: if `q` reused
`p`'s address, the byte there belongs to `q`'s allocation `np (st2 st0)`, which is fresh (`> np st0`);
otherwise the root `nk st0` was deleted by `free p` and `q`'s `malloc` did not add it back. -/
theorem dfree_not_live (st0 : FusedS) :
    ¬ GlueF4.LiveHeapStart (mallocSt (st2 st0) qId).1 (nk st0) (np st0) := by
  rintro ⟨hlive, mb, hrd⟩
  have hσ : (mallocSt (st2 st0) qId).1 = Equiv.Bridge.VState.allocHeap
      { (st2 st0).1 with state_provenance := np (st2 st0) } (np (st2 st0)) (nk (st2 st0)) bytes16 := rfl
  rw [hσ] at hlive hrd
  by_cases hk : nk (st2 st0) = nk st0
  · have h0 := Equiv.Bridge.read_allocHeap_in
      { (st2 st0).1 with state_provenance := np (st2 st0) } (np (st2 st0)) (nk (st2 st0)) bytes16 0 bytes16_pos
    rw [show Z.ofInt ((nk (st2 st0)).toInt + ((0 : Nat) : Int)) = nk st0 by
      rw [hk]; simpa using Equiv.Bridge.Num.Z_ofInt_toInt (nk st0)] at h0
    rw [h0] at hrd
    have hp : np (st2 st0) = np st0 := by
      have := congrArg (fun o => o.map (·.2)) hrd
      simp only [Option.map_some] at this
      exact Option.some.inj (Option.some.inj this)
    have hlt := Equiv.Ops.next_provenance_toNat_gt (np st0)
    have e : np (st2 st0) = Vellvm.Semantics.Interfaces.Provenance.next_provenance (np st0) := rfl
    rw [e] at hp
    rw [hp] at hlt
    exact Nat.lt_irrefl _ hlt
  · rw [(Equiv.Bridge.allocHeap_eq _ _ _ _).2.2, if_neg (fun h => hk h.1)] at hlive
    have e : Memory_stack_heap (state_memory_stack { (st2 st0).1 with state_provenance := np (st2 st0) }) =
        Vellvm.Utils.IntMaps.delete (nk st0) (Equiv.Ops.heapV (mallocSt st0 pId).1) := rfl
    rw [e, Equiv.Ops.lookup_delete, if_pos rfl] at hlive
    exact absurd hlive (by simp)

set_option maxHeartbeats 1000000 in
/-- **`dfree_direct.ll`'s body ends at a `BadFree`**: from a reached position at the head of
`malloc p; free p; malloc q; free p`, three library steps (`malloc`, `free`, `malloc`) reach the
second `free(p)`, whose argument is `p`'s stale pointer `(a1, i1)`: either `q` reused `a1`, and the
byte at `a1` now belongs to `q`'s fresh allocation `i2 ≠ i1`, or it did not, and `a1` is no heap
root (its root was deleted by the first `free`). -/
theorem dfree_body_bad {p : Equiv.Fragment.Prog} {F : FTab} (fr0 : VFrm) (st0 : FusedS)
    (log0 : N → Option LogE) (hR : GlueF4.Reach4 p F ⟨fr0, [], st0, log0⟩)
    {m1 m2 m3 m4 : List (metadata dtyp)} {c : code dtyp}
    (hc0 : fr0.code = mallocI pId m1 :: freeI 0 m2 :: mallocI qId m3 :: freeI 1 m4 :: c)
    (hm1 : metadata_range m1 = none) (hm2 : metadata_range m2 = none) (hm3 : metadata_range m3 = none) :
    ∃ x, GlueF4.Reach4 p F x ∧ GlueF4.BadFree F x := by
  -- step 1: `%p = malloc(16)`
  have r1 : RunsTo F _ st0 () (mallocSt st0 pId) := malloc_step F pId m1 hm1 fr0.va st0
  have hR1 := hR.lib (.intr fr0 _ _ [] st0 _ log0 _ (string% "malloc") hc0 rfl r1
    (logAfter_malloc F pId m1 st0 _ log0 (nk st0) (np st0) (RMLaw.lookup_add_eq _ _ _)))
    (GlueF4.LibHeadOK.of_intr (n := string% "malloc") hc0 rfl) rfl
  -- step 2: `free(%p)`, of the root `a1 = nk st0`
  have ha1 : (nk st0).toInt ≠ 0 := Int.ne_of_gt (Equiv.Sim.VMainF1.next_key_pos _ _)
  have hl1 : Vellvm.Utils.IntMaps.lookup (nk st0) (Equiv.Ops.heapV (mallocSt st0 pId).1) =
      some (blk1 st0) := by
    show Vellvm.Utils.IntMaps.lookup (nk st0) (Memory_stack_heap (state_memory_stack
      (Equiv.Bridge.VState.allocHeap _ (np st0) (nk st0) bytes16))) = _
    rw [(Equiv.Bridge.allocHeap_eq _ _ _ _).2.2, if_pos ⟨rfl, bytes16_pos⟩]
  have hp1 : Maps.lookup pId (locals (mallocSt st0 pId)) = some (ptrv (nk st0) (np st0)) :=
    RMLaw.lookup_add_eq _ _ _
  have r2 : RunsTo F _ (mallocSt st0 pId) () (st2 st0) := free_step F 0 m2 hm2 fr0.va (mallocSt st0 pId) (nk st0) _ hp1 ha1 _ hl1
  have hR2 := hR1.lib (.intr _ _ _ [] _ _ _ _ (string% "free") rfl rfl r2 (logAfter_free _ _ _ _ _ _))
    (GlueF4.LibHeadOK.of_intr (n := string% "free") rfl rfl) rfl
  -- step 3: `%q = malloc(16)`
  have r3 : RunsTo F _ _ () _ := malloc_step F qId m3 hm3 fr0.va (st2 st0)
  have hR3 := hR2.lib (.intr _ _ _ [] _ _ _ _ (string% "malloc") rfl rfl r3
    (logAfter_malloc F qId m3 _ _ _ _ _ (RMLaw.lookup_add_eq _ _ _)))
    (GlueF4.LibHeadOK.of_intr (n := string% "malloc") rfl rfl) rfl
  refine ⟨_, hR3, ptrT, EXP_Ident (ID_Local pId), ptrv (nk st0) (np st0), nk st0, ?_, ?_,
    ⟨_, rfl, rfl⟩, ha1, ?_⟩
  · have hF : GlueF4.isFreeExp freeE = true := by decide +kernel
    simp only [GlueF4.headFree, hF, ite_true]
  · have hp3 : Maps.lookup pId (locals (mallocSt (st2 st0) qId)) = some (ptrv (nk st0) (np st0)) := by
      rw [lookup_mallocSt_ne _ qId_ne_pId, st2, locals_pair]; exact hp1
    intro _ _ r _ k
    exact VRun_atom r _ _ k _ _ (by simp only [atomVal, hp3])
  · rintro ⟨aid, hpo, hlive, mb, hrd⟩
    simp only [ptrOf, Equiv.Bridge.VPtr.aid?, Option.map_some, Option.some.injEq,
      Prod.mk.injEq, true_and] at hpo
    subst hpo
    exact dfree_not_live st0 ⟨hlive, mb, hrd⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
/-- **`dfree_direct.ll`'s real run reaches a `BadFree`**: Vellvm's own run of `dfreeP` reaches
`@main`'s entry `x0` (`reach4_entry`), whose code is `malloc p; free p; malloc q; free p; …`
(`dfree_code`), and `dfree_body_bad` steps to the second `free(p)`. -/
theorem dfree_entry_bad : ∃ F x, GlueF4.Reach4 dfreeP F x ∧ GlueF4.BadFree F x := by
  have hrv : Equiv.Whole.runV dfreeP = interpreter [string.ofString "todo"] (link_all [dfreeP] []) :=
    congrArg (fun a => interpreter [a] (link_all [dfreeP] [])) (by decide +kernel)
  obtain ⟨F, fv, s0, h1, hfv, -, -, -, hV, hnull_, htab_, hlib_, -, -, -, -, -⟩ :=
    Equiv.Ops.MemInvInitF4.interpreter_main_entry_F4_pre (link_all [dfreeP] []) dfreeV dfreeDf lower_dfree
      (by rw [← lower_dfree]; exact hba_dfree) (by decide +kernel)
      (by rw [dfree_defs]; intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; subst hd; decide +kernel)
      (by rw [dfree_globs]; intro g hg; cases hg)
      (by rw [dfree_globs]; intro g hg; cases hg)
      (fun _ => (DVALUE_Base DVALUE_None, [])) (by rw [dfree_globs]; intro g hg; cases hg)
      (by rw [dfree_defs]; simp) (by rw [Equiv.Sim.VMainF1.main_str]; rfl)
  obtain ⟨hfind, hlen⟩ := dfree_facts
  let pa : Vellvm.Semantics.Interfaces.Pointer.ptr := (Z.ofInt 8, some [N.ofNat 1])
  obtain ⟨σ1, va, hal, σ2, hst, -, -⟩ := va_ok
    (mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance) pa
    s0.1.state_memory_stack.Memory_stack_frame_stack initial_frame rfl
  have hcomb : combine_lists_varargs (df_args dfreeDf) (mainArgs pa) =
      Vellvm.Semantics.EOU.raise_ret ([], mainArgs pa) := by
    generalize df_args dfreeDf = l at hlen
    match l, hlen with
    | [], _ => rfl
  let x0 : VPos := ⟨entryFrm dfreeDf dfreeB0 (some va), [], callStV s0 σ2 [], fun _ => none⟩
  have he : VMainEntry (lower dfreeP) F fv (mainArgs pa) s0 x0 := by
    rw [lower_dfree]
    exact ⟨dfreeDf, dfreeB0, [], mainArgs pa, σ1, σ2, va, by rw [dfree_defs]; simp,
      by rw [Equiv.Sim.VMainF1.main_str]; rfl, hfv, hfind, hcomb, hal, hst, rfl⟩
  have hR : GlueF4.Reach4 dfreeP F x0 :=
    GlueF4.reach4_entry modF4_dfree hba_dfree (hrv ▸ h1) he (lower_dfree ▸ hV) (lower_dfree ▸ ⟨hnull_, htab_⟩) (lower_dfree ▸ hlib_) rfl
  obtain ⟨m1, m2, m3, m4, c, hc, hm1, hm2, hm3, -⟩ := dfree_code
  exact ⟨F, dfree_body_bad x0.top x0.st x0.log hR hc hm1 hm2 hm3⟩

/-- **Mutation** (rule 6): `dfree_direct.ll` violates `FreeOk`. Its second `free(p)` frees `p`'s
stale pointer after `q`'s `malloc` (`dfree_entry_bad`): Vellvm runs it (it frees whatever heap block
starts at the address, or none) and LLVM2Lean gives UB (D-0042). -/
theorem not_freeOk_dfree : ¬ GlueF4.FreeOk dfreeP := fun h =>
  let ⟨F, x, hR, hB⟩ := dfree_entry_bad
  h F x hR hB

end Equiv.Whole.FreeF4Examples
