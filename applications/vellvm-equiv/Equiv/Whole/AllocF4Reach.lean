import Equiv.Ops.MemInvInitMainIntr
import Equiv.Ops.MemInvInitF4V
import Equiv.Ops.GInitF4
import Equiv.Whole.AllocF4Examples
import Equiv.Whole.RunHypF3Flags23

/-!
# `MallocBound`'s instance and mutation on `Reach4`

`not_mallocBound_big`: `mallocbig.ll`'s run on F4's machine reaches its first instruction,
`call ptr @malloc(i64 2^63)`, at `@main`'s entry (`Reach4` at `VSteps4.refl`, the entry from
`MemInvInitMain.interpreter_main_entry_F3i`), where the literal evaluates (`EvalTo`, `VRun_atom`) to
the `i64` whose unsigned value is `2^63`, so `RunHypF3.AllocOk`'s `req < 2^63` fails
(`BadBoundMalloc`). Nothing is allocated: the predicate is read before Vellvm's `handle_malloc`.

`mallocBound_small` (the instance, stated and proved here):
from any `Reach4` position of `mallocsmall.ll`, `@main`'s entry (`small_entry`: the varargs block of
`mainArgs` adds 12 bytes, so keys stay `< 80` and at most 48 bytes are live, from `EntryPinF4`'s
`.inl` bound at provenance `≤ 4` or its `.inr` bound `lowBound = 37`) steps only through the code of
its one block (`spos_steps`: the `malloc` head takes a `LibCallStep` (`VStep4.lib_of_intr`), the
`store` and `load` an instruction step, and the `ret` none), so `headMalloc` is `some` only at the
entry itself. There the literal `4` evaluates (`EvalTo.det`) to the `i64` `4`, and `AllocOk` holds:
`4 < 2^63`, `48 + 4 ≤ BV`, `8 ≤ PlaceOk.B` and `nextAddr ≤ 80 + 8` (`EntryBound.nextKey_le`).
-/

namespace Equiv.Whole.AllocF4Examples
open Equiv Equiv.Corr Equiv.Whole Vellvm.Numeric Vellvm.Semantics.DynamicValues
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.EOU Vellvm.Syntax.RawIdMaps
open Equiv.Sim Equiv.Sim.VInstr Equiv.Whole.RunHypF3 ITree Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.LLVMEvents
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

def bigDf : definition dtyp (cfg dtyp) := (lower bigP).m_definitions[0]!
def bigDm : declaration dtyp := (lower bigP).m_declarations[0]!
def bigB0 : block dtyp := (blks (df_instrs bigDf))[0]!
set_option maxRecDepth 10000 in
theorem big_defs : (lower bigP).m_definitions = [bigDf] := by unfold bigDf; rfl
set_option maxRecDepth 10000 in
theorem big_decls : (lower bigP).m_declarations = [bigDm] := by unfold bigDm; rfl
set_option maxRecDepth 10000 in
theorem big_globs : (lower bigP).m_globals = [] := rfl

abbrev p63 : int_syntax := Number.IntDecimal (Decimal.Pos (Decimal.D9 (Decimal.D2 (Decimal.D2 (Decimal.D3 (Decimal.D3 (Decimal.D7 (Decimal.D2 (Decimal.D0 (Decimal.D3 (Decimal.D6 (Decimal.D8 (Decimal.D5 (Decimal.D4 (Decimal.D7 (Decimal.D7 (Decimal.D5 (Decimal.D8 (Decimal.D0 (Decimal.D8 Decimal.Nil))))))))))))))))))))
abbrev i64 : dtyp := DTYPE_Base (DTYPE_I 64)
abbrev mallocE : exp dtyp := EXP_Ident (ID_Global (Name (string% "malloc")))
set_option maxRecDepth 10000 in
theorem big_find : RM.find (init (df_instrs bigDf)) (ocfg_map (blks (df_instrs bigDf))) = some bigB0 := rfl
set_option maxRecDepth 10000 in
theorem big_args : (df_args bigDf).length = 0 := rfl
set_option maxRecDepth 10000 in
theorem big_head : ∃ rt ta md c, blk_code bigB0 =
    ((IId (Name (string% "p")), INSTR_Call (rt, mallocE) [((ta, EXP_Integer p63), [])] [] []), md) :: c ∧
    ta = i64 := by
  refine ⟨_, _, _, _, by with_unfolding_all rfl, ?_⟩
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]

def dvP63 : dvalue :=
  match Vellvm.Semantics.Denotation.denote_int_syntax_as_int i64 p63 with
  | raise_ret v => v
  | _ => DVALUE_Base DVALUE_Poison
def isRetP63 : EOU dvalue → Bool
  | raise_ret _ => true
  | _ => false
theorem p63_ret : isRetP63 (Vellvm.Semantics.Denotation.denote_int_syntax_as_int i64 p63) = true := by
  decide +kernel
theorem atom_p63 (l : _) : atomVal l (some i64) (EXP_Integer p63) = some dvP63 := by
  have h := p63_ret
  show (match Vellvm.Semantics.Denotation.denote_int_syntax_as_int i64 p63 with
      | raise_ret v => some v
      | _ => none) = some dvP63
  unfold dvP63
  revert h
  generalize Vellvm.Semantics.Denotation.denote_int_syntax_as_int i64 p63 = r
  cases r <;> simp [isRetP63]
def vbP63 : dvalue_base :=
  match dvalue_to_dvalue_base dvP63 with
  | raise_ret b => b
  | _ => DVALUE_Poison
def isRetB : EOU dvalue_base → Bool
  | raise_ret _ => true
  | _ => false
theorem p63_base0 : isRetB (dvalue_to_dvalue_base dvP63) = true := by decide +kernel
theorem p63_base : dvalue_to_dvalue_base dvP63 = raise_ret vbP63 := by
  have h := p63_base0
  unfold vbP63
  revert h
  generalize dvalue_to_dvalue_base dvP63 = r
  cases r <;> simp [isRetB]
theorem p63_req : (Z.to_N (dvalue_base_int_unsigned vbP63)).toNat = 2 ^ 63 := by decide +kernel
theorem big_malloc : GlueF4.isMallocExp mallocE = true := by decide +kernel



/-- **Mutation**: `mallocbig.ll`'s first instruction is `malloc(2^63)`, reachable from `@main`'s
entry (`Reach4` at `VSteps4.refl`), and `2^63 < 2^63` fails (`BadBoundMalloc`, read before Vellvm
allocates). -/
theorem not_mallocBound_big : ¬ GlueF4.MallocBound bigP := by
  intro hB
  have hrv : runV bigP = interpreter [string.ofString "todo"] (link_all [bigP] []) :=
    congrArg (fun a => interpreter [a] (link_all [bigP] [])) (by decide +kernel)
  have hnd : (((lower bigP).m_declarations ++ (lower bigP).m_definitions.map df_prototype).map dc_name ++
      (lower bigP).m_globals.map (·.g_ident)).Nodup := by
    rw [big_globs, big_decls, big_defs]; decide +kernel
  obtain ⟨F, fv, s0, h1, hfv, -, -, -, hV, hnull, htab, hlib, -⟩ :=
    Equiv.Ops.MemInvInitF4.interpreter_main_entry_F4_pre (link_all [bigP] []) (lower bigP) bigDf rfl
      (by decide +kernel) hnd
      (by rw [big_defs]; intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; subst hd; decide +kernel)
      (by rw [big_globs]; intro g hg; cases hg) (by rw [big_globs]; intro g hg; cases hg)
      (fun g => Equiv.Ops.GInitF4.iniOf g) (by rw [big_globs]; intro g hg; cases hg)
      (by rw [big_defs]; simp) (by rw [Equiv.Sim.VMainF1.main_str]; rfl)
  let pa : Vellvm.Semantics.Interfaces.Pointer.ptr := (Z.ofInt 8, some [N.ofNat 1])
  have hpin4 : GlueF4.EntryPin4 (lower bigP) s0 :=
    GlueF4.entryPin4_F3 big_globs (by simpa [big_globs] using hnd) (by decide +kernel) hV
  have hcomb : combine_lists_varargs (df_args bigDf) (mainArgs pa) = raise_ret ([], mainArgs pa) := by
    have hlen := big_args
    generalize df_args bigDf = l at hlen
    match l, hlen with
    | [], _ => rfl
  let σp : state := mkState (pushMS s0.1.state_memory_stack) s0.1.state_provenance
  obtain ⟨σv1, va, hva1, σv2, hva2, -⟩ := Equiv.Sim.VInstr.va_ok σp pa _ _ rfl
  let s := callStV s0 σv2 []
  have hx0 : VMainEntry (lower bigP) F fv (mainArgs pa) s0 ⟨entryFrm bigDf bigB0 (some va), [], s, fun _ => none⟩ :=
    ⟨bigDf, bigB0, [], mainArgs pa, σv1, σv2, va, by rw [big_defs]; simp, by rw [Equiv.Sim.VMainF1.main_str]; rfl,
      hfv, big_find, hcomb, hva1, hva2, rfl⟩
  have hR : GlueF4.Reach4 bigP F ⟨entryFrm bigDf bigB0 (some va), [], s, fun _ => none⟩ :=
    ⟨fv, mainArgs pa, s0, _, hrv ▸ h1, hx0, .refl _, .inr ⟨hpin4, hV⟩,
      (fun g hg => by rw [big_globs] at hg; cases hg), ⟨pa, rfl⟩, hV, ⟨hnull, htab⟩, hlib, rfl⟩
  obtain ⟨rt, ta, md, c, hcode, hta⟩ := big_head
  subst hta
  refine hB F _ hR ⟨i64, EXP_Integer p63, dvP63, vbP63, ?_, ?_, p63_base, ?_⟩
  · show (match (entryFrm bigDf bigB0 (some va)).code with
      | ((_, INSTR_Call (_, f) [((t, e), _)] _ _), _) :: _ =>
          if GlueF4.isMallocExp f then some (t, e) else none
      | _ => none) = _
    simp only [entryFrm, hcode, big_malloc, ite_true]
  · intro T O r _ k
    exact VRun_atom r _ _ k _ dvP63 (atom_p63 _)
  · show ¬ AllocOk _ (Z.to_N (dvalue_base_int_unsigned vbP63)).toNat _ _
    rw [p63_req]
    intro h; exact absurd h.1 (by decide)

/-! ## The instance: `mallocsmall.ll` -/

def smallDf : definition dtyp (cfg dtyp) := (lower smallP).m_definitions[0]!
def smallDm : declaration dtyp := (lower smallP).m_declarations[0]!
def smallB0 : block dtyp := (blks (df_instrs smallDf))[0]!
set_option maxRecDepth 10000 in
theorem small_defs : (lower smallP).m_definitions = [smallDf] := by unfold smallDf; rfl
set_option maxRecDepth 10000 in
theorem small_decls : (lower smallP).m_declarations = [smallDm] := by unfold smallDm; rfl
set_option maxRecDepth 10000 in
theorem small_globs : (lower smallP).m_globals = [] := rfl
set_option maxRecDepth 10000 in
theorem small_find : RM.find (init (df_instrs smallDf)) (ocfg_map (blks (df_instrs smallDf))) = some smallB0 := rfl
set_option maxRecDepth 10000 in
theorem small_args : (df_args smallDf).length = 0 := rfl
open Vellvm.Semantics.Handlers.Memory (memM_interp next_key_with_alignment)
open Vellvm.Utils.IntMaps
abbrev c4 : exp dtyp := EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D4))
set_option maxRecDepth 10000 in
theorem small_code : ∃ rt ta md0 n a1 a2 an1 m1 v t a3 an2 m2 iid dt op mt, blk_code smallB0 =
    [((IId (Name (string% "p")), INSTR_Call (rt, mallocE) [((ta, c4), [])] [] []), md0),
     ((IVoid n, INSTR_Store a1 a2 an1), m1), ((IId v, INSTR_Load t a3 an2), m2)] ∧
    blk_term smallB0 = ((iid, TERM_Ret (dt, op)), mt) ∧ ta = i64 := by
  refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, by with_unfolding_all rfl, by with_unfolding_all rfl, ?_⟩
  rw [typ_to_dtyp]; simp [typ_to_dtyp_base_option]

open Vellvm.Semantics.Handlers.Memory (memM_interp next_key_with_alignment) in
open Vellvm.Utils.IntMaps in
theorem small_entry {F : FTab} {fv : dvalue} {a : List (dtyp × dvalue)} {s0 : FusedS} {x0 : VPos}
    (hVE : VMainEntry (lower smallP) F fv a s0 x0)
    (hkeys : ∀ k, IM.find k (Memory_stack_memory (state_memory_stack s0.1)) ≠ none →
      k.toInt < 16 * ((4 : Nat) : Int))
    (hlive : vlive s0.1 ≤ 36) (hpa : ArgsPin a) :
    ∃ va s, x0 = ⟨entryFrm smallDf smallB0 (some va), [], s, fun _ => none⟩ ∧
      (∀ k, IM.find k (Memory_stack_memory (state_memory_stack s.1)) ≠ none → k.toInt < 16 * ((5 : Nat) : Int)) ∧
      vlive s.1 ≤ 48 := by
  obtain ⟨pa, rfl⟩ := hpa
  obtain ⟨df, b0, bs, vs, σ1, σ2, va, hdf, -, -, hb, hcomb, hA, hS, rfl⟩ := hVE
  rw [small_defs] at hdf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hdf
  subst df
  rw [small_find] at hb; cases hb
  have hc : combine_lists_varargs (df_args smallDf) (Equiv.Sim.VInstr.mainArgs pa) = raise_ret ([], Equiv.Sim.VInstr.mainArgs pa) := by
    have hlen := small_args
    generalize df_args smallDf = l at hlen
    match l, hlen with
    | [], _ => rfl
  rw [hc] at hcomb; cases hcomb
  refine ⟨va, _, rfl, ?_⟩
  have hA' := Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hA
  rw [Equiv.Ops.AllocaAux.alloca_run _ _ _ _ rfl] at hA'
  injection hA' with hA'
  injection hA' with hσ1 hva
  have hS' := Equiv.Ops.MemInvInitMain.runMemE_of_memM_interp hS
  have hk : Equiv.Ops.KeepsOwn (handle_memoryM (Store (DTYPE_Struct true (List.map Prod.fst (Equiv.Sim.VInstr.mainArgs pa)))
      (DVALUE_Base (DVALUE_Pointer va)) (canonicalize_agg (DTYPE_Struct true (List.map Prod.fst (Equiv.Sim.VInstr.mainArgs pa)))
        (List.map Prod.snd (Equiv.Sim.VInstr.mainArgs pa))))) := by
    simp only [handle_memoryM]; keeps_own
  have hown := (hk σ1 σ2 () hS').2
  have hsz : vlive σ2 = vlive σ1 := by
    unfold vlive
    exact (RunHypF3Flags23.size_eq_of_find _ _ (fun k => by
      have := hown k
      unfold Equiv.Ops.memV read_byte_raw_mem at this
      cases h1 : IM.find k (Memory_stack_memory (state_memory_stack σ2)) <;>
        cases h2 : IM.find k (Memory_stack_memory (state_memory_stack σ1)) <;> simp_all))
  have hfk : ∀ k, (IM.find k (Memory_stack_memory (state_memory_stack σ2))).isSome =
      (IM.find k (Memory_stack_memory (state_memory_stack σ1))).isSome := by
    intro k
    have := hown k
    unfold Equiv.Ops.memV read_byte_raw_mem at this
    cases h1 : IM.find k (Memory_stack_memory (state_memory_stack σ2)) <;>
      cases h2 : IM.find k (Memory_stack_memory (state_memory_stack σ1)) <;> simp_all
  have hal : (Vellvm.Semantics.Interfaces.Sizeof.dtyp_alignment
      (DTYPE_Struct true (List.map Prod.fst (Equiv.Sim.VInstr.mainArgs pa)))).preferred_alignment = 1 := by
    have e : List.map Prod.fst (Equiv.Sim.VInstr.mainArgs pa) = [DTYPE_Base (DTYPE_I 32), DTYPE_Base DTYPE_Pointer] := rfl
    rw [e]; decide +kernel
  have hlen12 : (Vellvm.Utils.ListUtil.concat_acc (Vellvm.Utils.ListUtil.repeatN 1
      (generate_poison_bytes (DTYPE_Struct true (List.map Prod.fst (Equiv.Sim.VInstr.mainArgs pa)))))).length = 12 := by
    have e : List.map Prod.fst (Equiv.Sim.VInstr.mainArgs pa) = [DTYPE_Base (DTYPE_I 32), DTYPE_Base DTYPE_Pointer] := rfl
    rw [Equiv.Ops.MainEntryF4.alloc_bytes_len, e]; decide +kernel
  rw [hal] at hσ1
  generalize hb : Vellvm.Utils.ListUtil.concat_acc _ = bytes at hσ1 hlen12
  have hnk := Equiv.Ops.EntryBound.nextKey_le (Memory_stack_memory (pushMS s0.1.state_memory_stack)) 4 1 (by decide) hkeys
  have h1 : (1 : N).toNat = 1 := rfl
  rw [h1] at hnk
  generalize hva0 : next_key_with_alignment _ 1 = addr0 at hσ1 hnk
  refine ⟨fun k hk => ?_, ?_⟩
  · have hk1 : IM.find k (Memory_stack_memory (state_memory_stack σ1)) ≠ none := by
      have := hfk k
      intro hn; apply hk
      show IM.find k (Memory_stack_memory (state_memory_stack σ2)) = none
      rw [hn] at this
      cases h : IM.find k (Memory_stack_memory (state_memory_stack σ2)) <;> simp_all
    rw [← hσ1] at hk1
    by_cases hin : ∃ j : Nat, j < bytes.length ∧ k = Z.ofInt (addr0.toInt + j)
    · obtain ⟨j, hj, rfl⟩ := hin
      simp only [Z.toInt_ofInt]; push_cast at hnk ⊢; omega
    · have := hkeys k (by
        have e := Equiv.Bridge.find_add_all_index_acc_out (Vellvm.Semantics.Implementations.Memory.memory_bytes_to_bytes (some (Vellvm.Semantics.Interfaces.Provenance.next_provenance
          s0.1.state_provenance)) bytes) addr0 (Memory_stack_memory (pushMS s0.1.state_memory_stack)) k
          (by simpa [Equiv.Sim.VInstr.memory_bytes_to_bytes_eq] using fun j hj he => hin ⟨j, hj, he⟩)
        have hk' := hk1
        erw [Equiv.Bridge.allocStack_mem] at hk'
        rw [e] at hk'; exact hk')
      push_cast at this; omega
  · show vlive σ2 ≤ 48
    rw [hsz, ← hσ1]
    unfold vlive
    rw [Equiv.Bridge.allocStack_mem]
    have := Equiv.Ops.EntryBound.size_add_all_le (Vellvm.Semantics.Implementations.Memory.memory_bytes_to_bytes (some (Vellvm.Semantics.Interfaces.Provenance.next_provenance
      s0.1.state_provenance)) bytes) addr0 (Memory_stack_memory (pushMS s0.1.state_memory_stack))
    rw [Equiv.Sim.VInstr.memory_bytes_to_bytes_eq, List.length_map, hlen12] at this
    have hl : (IM.elements (Memory_stack_memory (pushMS s0.1.state_memory_stack))).length ≤ 36 := hlive
    rw [Equiv.Sim.VInstr.memory_bytes_to_bytes_eq]; exact Nat.le_trans this (by omega)

/-- The positions of `mallocsmall.ll`'s run from the entry `x0`: `@main`'s frame with its first
`k ≤ 3` instructions run, and `x0` itself at `k = 0` (only the entry's state is read). -/
def SPos (x0 x : VPos) : Prop :=
  x.callers = [] ∧ x.top.term = x0.top.term ∧ ∃ k ≤ 3, x.top.code = x0.top.code.drop k ∧ (k = 0 → x = x0)

set_option maxRecDepth 10000 in
theorem spos_step {F : FTab} {x0 x y : VPos} (hc0 : x0.top.code = blk_code smallB0)
    (ht0 : x0.top.term = blk_term smallB0)
    (hx : SPos x0 x) (h : GlueF4.VStep4 (lower smallP) F x y) : SPos x0 y := by
  obtain ⟨rt, ta, md0, n, a1, a2, an1, m1, v, t, a3, an2, m2, iid, dt, op, mt, hcode, hterm, -⟩ := small_code
  obtain ⟨fr, cs, s, log⟩ := x
  obtain ⟨hk, ht, k, hk3, hc, h0⟩ := hx
  simp only at hk ht hc
  subst hk
  rw [hc0, hcode] at hc
  -- every step drops the head instruction and keeps the frame's terminator
  have drop1 : ∀ (i : VInstrT) (c : code dtyp), fr.code = i :: c → c = (blk_code smallB0).drop (k + 1) →
      k + 1 ≤ 3 → (∀ y', y' = y → y.callers = [] ∧ y.top = { fr with code := c }) → SPos x0 y := by
    intro i c hci hcd hk' hy
    obtain ⟨hyc, hyt⟩ := hy y rfl
    refine ⟨hyc, by rw [hyt]; exact ht, k + 1, hk', by rw [hyt, hc0]; exact hcd, fun h => by omega⟩
  obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  · have hn : GlueF4.libIntr? ((IId (Name (string% "p")), INSTR_Call (rt, mallocE) [((ta, c4), [])] [] []), md0) =
        some (string% "malloc") := rfl
    simp only [List.drop] at hc
    have hl := GlueF4.VStep4.lib_of_intr (x := ⟨fr, [], s, log⟩) hc hn h
    cases hl with
    | intr _ i c _ _ s' _ log' _ hc' =>
      rw [hc] at hc'; cases hc'
      exact drop1 _ _ hc (by rw [hcode]; rfl) (by omega) (fun _ _ => ⟨rfl, rfl⟩)
    | io _ i c _ _ _ s' _ _ _ _ _ _ _ _ hc' _ hn' =>
      rw [hc] at hc'; cases hc'; rw [hn] at hn'; cases hn'
  all_goals simp only [List.drop] at hc
  · rcases h with ⟨hv, -⟩ | ⟨hl, -⟩
    · obtain ⟨s', log', rfl, -⟩ := RunHypF3Ctl.vstep_instr_inv hc rfl hv
      exact drop1 _ _ hc (by rw [hcode]; rfl) (by omega) (fun _ _ => ⟨rfl, rfl⟩)
    · cases hl with
      | intr _ i c _ _ s' _ log' _ hc' =>
        rw [hc] at hc'; cases hc'
        exact drop1 _ _ hc (by rw [hcode]; rfl) (by omega) (fun _ _ => ⟨rfl, rfl⟩)
      | io _ i c _ _ _ s' _ _ _ _ _ _ _ _ hc' =>
        rw [hc] at hc'; cases hc'
        exact drop1 _ _ hc (by rw [hcode]; rfl) (by omega) (fun _ _ => ⟨rfl, rfl⟩)
  · rcases h with ⟨hv, -⟩ | ⟨hl, -⟩
    · obtain ⟨s', log', rfl, -⟩ := RunHypF3Ctl.vstep_instr_inv hc rfl hv
      exact drop1 _ _ hc (by rw [hcode]; rfl) (by omega) (fun _ _ => ⟨rfl, rfl⟩)
    · cases hl with
      | intr _ i c _ _ s' _ log' _ hc' =>
        rw [hc] at hc'; cases hc'
        exact drop1 _ _ hc (by rw [hcode]; rfl) (by omega) (fun _ _ => ⟨rfl, rfl⟩)
      | io _ i c _ _ _ s' _ _ _ _ _ _ _ _ hc' =>
        rw [hc] at hc'; cases hc'
        exact drop1 _ _ hc (by rw [hcode]; rfl) (by omega) (fun _ _ => ⟨rfl, rfl⟩)
  · rcases h with ⟨hv, -⟩ | ⟨hl, -⟩
    · exact absurd hv (RunHypF3Ctl.vstep_ret_nil hc _ _ _ _ (ht.trans (ht0.trans hterm)))
    · cases hl with
      | intr _ _ _ _ _ _ _ _ _ hc' => rw [hc] at hc'; cases hc'
      | io _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc' => rw [hc] at hc'; cases hc'

theorem spos_steps {F : FTab} {x0 x y : VPos} (hc0 : x0.top.code = blk_code smallB0)
    (ht0 : x0.top.term = blk_term smallB0)
    (hx : SPos x0 x) (h : GlueF4.VSteps4 (lower smallP) F x y) : SPos x0 y := by
  induction h with
  | refl => exact hx
  | step h1 _ ih => exact ih (spos_step hc0 ht0 hx h1)

theorem dv4_base : dvalue_to_dvalue_base RunHypF3Flags23.dv4 =
    raise_ret (DVALUE_I 64 (Vellvm.Semantics.VellvmIntegers.repr
      (Vellvm.Semantics.Attributes.denote_int_syntax (Number.IntDecimal (Decimal.Pos Decimal.Nil.D4))))) := rfl
theorem req4 : (Z.to_N (dvalue_base_int_unsigned (DVALUE_I 64 (Vellvm.Semantics.VellvmIntegers.repr
      (Vellvm.Semantics.Attributes.denote_int_syntax (Number.IntDecimal (Decimal.Pos Decimal.Nil.D4))))))).toNat = 4 := by
  decide +kernel

set_option maxRecDepth 10000 in
/-- **Instance**: `mallocsmall.ll`'s only `malloc` asks `4` bytes with nothing else live, so every
position of its run on F4's machine (`Reach4`, which steps over the `malloc` call) meets the
bound. -/
theorem mallocBound_small : GlueF4.MallocBound smallP := by
  intro F x hR hB
  obtain ⟨fv, a, s0, x0, -, hVE, hs, hpin, -, hpa, -⟩ := hR
  have hb : (∀ k, Vellvm.Utils.IntMaps.IM.find k (Memory_stack_memory (state_memory_stack s0.1)) ≠ none →
      k.toInt < 16 * ((4 : Nat) : Int)) ∧ vlive s0.1 ≤ 36 := by
    rcases hpin with ⟨hp, -⟩ | ⟨hp, -⟩
    · have hprov : s0.1.state_provenance.toNat ≤ 4 := by
        have := hp.2; rw [small_defs, small_decls, small_globs] at this; simpa using this
      refine ⟨fun k hk => ?_, ?_⟩
      · have := hp.key_lt k hk; rw [small_defs, small_decls, small_globs] at this; simpa using this
      · obtain ⟨μ, hV⟩ := hp.1
        have := hV.bound.live; unfold Equiv.Ops.LiveBound.VLive at this; unfold vlive; omega
    · obtain ⟨hk, hl⟩ := hp.bounds
      have hlb : Equiv.Ops.MemInvInitF4.lowBound (lower smallP) = 37 := by decide +kernel
      rw [hlb] at hk hl
      refine ⟨fun k hkk => ?_, by unfold Equiv.Ops.LiveBound.VLive at hl; unfold vlive; omega⟩
      cases hf : Vellvm.Utils.IntMaps.IM.find k (Memory_stack_memory (state_memory_stack s0.1)) with
      | none => exact absurd hf hkk
      | some b => have := (hk k b hf).2; push_cast; omega
  obtain ⟨va, s, rfl, hkeys, hlive⟩ := small_entry hVE hb.1 hb.2 hpa
  obtain ⟨rt, ta, md0, n, a1, a2, an1, m1, v, t, a3, an2, m2, iid, dt, op, mt, hcode, hterm, hta⟩ := small_code
  subst hta
  obtain ⟨-, -, k, hk3, hc, h0⟩ := spos_steps (x0 := ⟨entryFrm smallDf smallB0 (some va), [], s, fun _ => none⟩)
    rfl rfl ⟨rfl, rfl, 0, by omega, rfl, fun _ => rfl⟩ hs
  simp only [entryFrm] at hc
  rw [hcode] at hc
  obtain ⟨t', e, v', vb, hh, hev, hbase, hno⟩ := hB
  obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  · obtain rfl := h0 rfl
    simp only [GlueF4.headMalloc, entryFrm, hcode, big_malloc, ite_true, Option.some.injEq, Prod.mk.injEq] at hh
    obtain ⟨rfl, rfl⟩ := hh
    have hev' : EvalTo F (some i64) c4 s RunHypF3Flags23.dv4 := by
      intro T O r _ k
      exact VRun_atom r _ _ k _ _ (RunHypF3Flags23.atom_c4 _)
    obtain rfl := RunHypF3Reach.EvalTo.det hev hev'
    rw [dv4_base] at hbase; cases hbase
    apply hno
    dsimp only
    rw [req4]
    have hnk := Equiv.Ops.EntryBound.nextKey_le (Memory_stack_memory (state_memory_stack s.1)) 5 GlueF4.mallocAlign
      (by decide) hkeys
    have h8 : GlueF4.mallocAlign.toNat = 8 := rfl
    rw [h8] at hnk ⊢
    have e8 : N.ofNat 8 = (8 : N) := rfl
    unfold AllocOk BV Equiv.Ops.PlaceOk.B nextAddr
    rw [e8]
    refine ⟨by decide, ?_, by decide, ?_⟩
    · show vlive s.1 + 4 ≤ 2 ^ 22 / 2; omega
    · have e : GlueF4.mallocAlign = (8 : N) := rfl
      rw [e] at hnk; push_cast at hnk ⊢; omega
  all_goals simp [GlueF4.headMalloc, hc] at hh

end Equiv.Whole.AllocF4Examples
