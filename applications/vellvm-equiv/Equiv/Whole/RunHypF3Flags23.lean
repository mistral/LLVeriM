import Equiv.Whole.RunHypF3Ctl
import Equiv.Ops.VHeap
import Equiv.Examples.P3dF3
/-!
# `RunHypF3` on the corpus's `flags23.ll`

`third_party/llvm2lean/corpus/stage0/fidelity/flags23.ll` is the one corpus F3 program
with memory instructions:

```
define i32 @main() {
entry:
  %a = add nuw nsw i32 1, 2
  %b = or disjoint i32 %a, 8
  %c = icmp samesign ult i32 %b, 100
  %d = zext nneg i32 %b to i64
  %e = trunc nuw i64 %d to i32
  %p = alloca [4 x i32], align 16
  %q = getelementptr inbounds nuw i8, ptr %p, i64 4
  store i32 %e, ptr %q, align 4
  %v = load i32, ptr %q, align 4
  %s = select i1 %c, i32 %v, i32 0
  ret i32 %s
}
```

`runHypF3_flags23` proves `GlueF3.RunHypF3` on it in full, at every position `Reach` admits, as
`RunHypF3Ctl.runHypF3_d9a4` does for its control. `f_entry` inverts `VMainEntry` at the pinned
arguments: `@main` takes none, so the varargs block holds `mainArgs pa`'s two values (alignment 1);
its `store` keeps the owned keys (`KeepsOwn`), so the body starts with keys `< 64` and at most 36
live bytes (`EntryPin`'s bounds at provenance `≤ 3`). Then each `VStep` is inverted and fixed by
`RunsTo.det`:
- the five ops are quiet (`not_bad_of_quiet`);
- the `alloca` of 16 bytes at alignment 16 is placed at a 16-aligned `addr ∈ (0, 80]`
  (`EntryBound.nextKey_le`, `nk_dvd16`), so `AllocOk` holds, and the log records `⟨addr, 16, 16⟩`;
- the `gep` has steps `[(4, 1)]` (`steps4`) from offset 0, inside the 16-byte object
  (`gepInObject`), its base has provenance `some [aid]` (not `BadInboundsNull`), and its result is
  `addr + 4` (`gepQ`: no flag is violated);
- the `store` and the `load` access 4 bytes at offset 4 of the 16-byte, 16-aligned block, at a
  4-aligned address in `[4, 84]` (`access_ok16`);
- the `select` is quiet, and the `ret` has no successor.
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
open Equiv.Sim Equiv.Sim.VInstr Equiv.Whole.RunHypF3 Equiv.Whole.RunHypF3Reach Equiv.Whole.RunHypF3Ctl
open Equiv.Examples.P3dF3
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace Equiv.Whole.RunHypF3Flags23

def fDf : definition dtyp (cfg dtyp) := s0_fidelity_flags23V.m_definitions[0]!
def fB0 : block dtyp := (blks (df_instrs fDf))[0]!
set_option maxRecDepth 10000 in
theorem f_defs : s0_fidelity_flags23V.m_definitions = [fDf] := by unfold fDf s0_fidelity_flags23V; rfl
theorem f_decls : s0_fidelity_flags23V.m_declarations = [] := by decide +kernel
theorem f_globals : s0_fidelity_flags23V.m_globals = [] := by decide +kernel
set_option maxRecDepth 10000
abbrev aI : raw_id := Name (string% "a")
abbrev bI : raw_id := Name (string% "b")
abbrev cI : raw_id := Name (string% "c")
abbrev dI : raw_id := Name (string% "d")
abbrev eI : raw_id := Name (string% "e")
abbrev qI : raw_id := Name (string% "q")
abbrev sI : raw_id := Name (string% "s")
abbrev i64 : dtyp := DTYPE_Base (DTYPE_I 64)
abbrev i1 : dtyp := DTYPE_Base (DTYPE_I 1)
abbrev arrT : dtyp := DTYPE_Array false 4 i32
abbrev al16 : annotation dtyp := ANN_align (Number.IntDecimal (Decimal.Pos Decimal.Nil.D6.D1))
abbrev opA : exp dtyp := OP_IBinop (ibinop.Add true true) i32 (EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D1))) (EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D2)))
abbrev opB : exp dtyp := OP_IBinop (ibinop.Or true) i32 (EXP_Ident (ID_Local aI)) (EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D8)))
abbrev opC : exp dtyp := OP_ICmp true Ult i32 (EXP_Ident (ID_Local bI)) (EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D0.D0.D1)))
abbrev opD : exp dtyp := OP_Conversion (CONV_Pure (Zext true)) i32 (EXP_Ident (ID_Local bI)) i64
abbrev opE : exp dtyp := OP_Conversion (CONV_Pure (Trunc true false)) i64 (EXP_Ident (ID_Local dI)) i32
abbrev gfl : gep_flags := { gep_inbounds := true, gep_nusw := false, gep_nuw := true }
abbrev c4 : exp dtyp := EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D4))
abbrev opQ : exp dtyp := OP_GetElementPtr gfl (DTYPE_Base (DTYPE_I 8)) (DTYPE_Base DTYPE_Pointer, EXP_Ident (ID_Local pId)) [(i64, c4)]
abbrev qE : exp dtyp := EXP_Ident (ID_Local qI)
abbrev opS : exp dtyp := OP_Select [] (i1, EXP_Ident (ID_Local cI)) (i32, EXP_Ident (ID_Local vId)) (i32, EXP_Integer (Number.IntDecimal (Decimal.Pos Decimal.Nil.D0)))

set_option maxRecDepth 10000 in
theorem f_facts : RM.find (init (df_instrs fDf)) (ocfg_map (blks (df_instrs fDf))) = some fB0 ∧
    (df_args fDf).length = 0 ∧ ∃ m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 mT,
    blk_code fB0 = [((IId aI, INSTR_Op opA), m0), ((IId bI, INSTR_Op opB), m1), ((IId cI, INSTR_Op opC), m2),
      ((IId dI, INSTR_Op opD), m3), ((IId eI, INSTR_Op opE), m4), ((IId pId, INSTR_Alloca arrT [al16]), m5),
      ((IId qI, INSTR_Op opQ), m6),
      ((IVoid 0, INSTR_Store (i32, EXP_Ident (ID_Local eI)) (DTYPE_Base DTYPE_Pointer, qE) [al4]), m7),
      ((IId vId, INSTR_Load i32 (DTYPE_Base DTYPE_Pointer, qE) [al4]), m8),
      ((IId sI, INSTR_Op opS), m9)] ∧
    blk_term fB0 = ((IVoid 1, TERM_Ret (i32, EXP_Ident (ID_Local sI))), mT) :=
  ⟨rfl, rfl, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl⟩
def retOf : Option (EOU dvalue) → dvalue
  | some (raise_ret v) => v
  | _ => DVALUE_Base DVALUE_Poison
def vA : dvalue := retOf (opVal Maps.empty opA)
def vB : dvalue := retOf (opVal (Maps.add aI vA Maps.empty) opB)
def vC : dvalue := retOf (opVal (Maps.add bI vB Maps.empty) opC)
def vD : dvalue := retOf (opVal (Maps.add bI vB Maps.empty) opD)
def vE : dvalue := retOf (opVal (Maps.add dI vD Maps.empty) opE)
theorem opA_val (l : Vellvm.Semantics.Handlers.Local.local_env) : opVal l opA = some (raise_ret vA) := rfl
theorem opB_val (l : Vellvm.Semantics.Handlers.Local.local_env) (h : Maps.lookup aI l = some vA) : opVal l opB = some (raise_ret vB) := by
  have : opVal l opB = opVal (Maps.add aI vA Maps.empty) opB := by
    simp only [opVal, atomVal, h, RMLaw.lookup_add_eq]
  rw [this]; rfl
theorem opC_val (l : Vellvm.Semantics.Handlers.Local.local_env) (h : Maps.lookup bI l = some vB) : opVal l opC = some (raise_ret vC) := by
  have : opVal l opC = opVal (Maps.add bI vB Maps.empty) opC := by
    simp only [opVal, atomVal, h, RMLaw.lookup_add_eq]
  rw [this]; rfl
theorem opD_val (l : Vellvm.Semantics.Handlers.Local.local_env) (h : Maps.lookup bI l = some vB) : opVal l opD = some (raise_ret vD) := by
  have : opVal l opD = opVal (Maps.add bI vB Maps.empty) opD := by
    simp only [opVal, atomVal, h, RMLaw.lookup_add_eq]
  rw [this]; rfl
theorem opE_val (l : Vellvm.Semantics.Handlers.Local.local_env) (h : Maps.lookup dI l = some vD) : opVal l opE = some (raise_ret vE) := by
  have : opVal l opE = opVal (Maps.add dI vD Maps.empty) opE := by
    simp only [opVal, atomVal, h, RMLaw.lookup_add_eq]
  rw [this]; rfl
theorem vE_base : ∃ d, vE = DVALUE_Base d := ⟨_, rfl⟩
open Vellvm.Utils.IntMaps in
theorem size_eq_of_find {A B : Type} (M1 : IM.t A) (M2 : IM.t B)
    (h : ∀ k, (IM.find k M1).isSome = (IM.find k M2).isSome) :
    (IM.elements M1).length = (IM.elements M2).length := by
  let T1 : Std.TreeMap Z A IM.cmp := M1
  let T2 : Std.TreeMap Z B IM.cmp := M2
  show (Std.TreeMap.toList T1).length = (Std.TreeMap.toList T2).length
  rw [Std.TreeMap.length_toList, Std.TreeMap.length_toList, ← Std.TreeMap.length_keys, ← Std.TreeMap.length_keys]
  apply List.Perm.length_eq
  rw [List.perm_ext_iff_of_nodup Std.TreeMap.nodup_keys Std.TreeMap.nodup_keys]
  intro k
  rw [Std.TreeMap.mem_keys, Std.TreeMap.mem_keys, Std.TreeMap.mem_iff_isSome_getElem?, Std.TreeMap.mem_iff_isSome_getElem?]
  have := h k
  have e1 : T1.get? k = IM.find k M1 := rfl
  have e2 : T2.get? k = IM.find k M2 := rfl
  show (T1.get? k).isSome = true ↔ (T2.get? k).isSome = true
  rw [e1, e2, this]
open Vellvm.Utils.IntMaps in
theorem nk_dvd16 {A : Type} (mem : IM.t A) : (16:Int) ∣ (next_key_with_alignment mem 16).toInt := by
  have key : ∀ x : N, (16:Int) ∣ (Z.of_N (Vellvm.Semantics.Handlers.Memory.pad_to 16 x)).toInt := by
    intro x
    rw [Equiv.Bridge.Num.Z_of_N_toInt]
    have : (Vellvm.Semantics.Handlers.Memory.pad_to 16 x).toNat = LLVM2Lean.IR.alignTo x.toNat (16:N).toNat :=
      Equiv.Ops.pad_to_toNat _ _
    rw [this]
    have h4 : (16:N).toNat = 16 := rfl
    rw [h4]; exact Int.natCast_dvd_natCast.2 (LLVM2Lean.IR.alignTo_dvd _ _ (by decide))
  unfold next_key_with_alignment
  split <;> exact key _

open Vellvm.Utils.IntMaps in
theorem f_entry {F : FTab} {fv : dvalue} {a : List (dtyp × dvalue)} {s0 : FusedS} {x0 : VPos}
    (hVE : VMainEntry s0_fidelity_flags23V F fv a s0 x0) (hpin : EntryPin s0_fidelity_flags23V s0)
    (hpa : ArgsPin a) : ∃ va s, x0 = ⟨entryFrm fDf fB0 (some va), [], s, fun _ => none⟩ ∧
      (∀ k, IM.find k (Memory_stack_memory (state_memory_stack s.1)) ≠ none → k.toInt < 64) ∧
      vlive s.1 ≤ 36 := by
  obtain ⟨pa, rfl⟩ := hpa
  obtain ⟨df, b0, bs, vs, σ1, σ2, va, hdf, -, -, hb, hcomb, hA, hS, rfl⟩ := hVE
  rw [f_defs] at hdf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hdf
  subst df
  obtain ⟨hfind, hlen, -⟩ := f_facts
  rw [hfind] at hb; cases hb
  have hc : combine_lists_varargs (df_args fDf) (Equiv.Sim.VInstr.mainArgs pa) = raise_ret ([], Equiv.Sim.VInstr.mainArgs pa) := by
    generalize df_args fDf = l at hlen
    match l, hlen with
    | [], _ => rfl
  rw [hc] at hcomb; cases hcomb
  refine ⟨va, _, rfl, ?_⟩
  -- the entry bounds
  have hprov : s0.1.state_provenance.toNat ≤ 3 := by
    have := hpin.2; rw [f_defs, f_decls, f_globals] at this; simpa using this
  obtain ⟨μ, hV⟩ := hpin.1
  have hlive : vlive s0.1 ≤ 24 := by
    have := hV.bound.live; unfold Equiv.Ops.LiveBound.VLive at this; unfold vlive; omega
  have hkeys : ∀ k, IM.find k (Memory_stack_memory (state_memory_stack s0.1)) ≠ none →
      k.toInt < 16 * ((3 : Nat) : Int) := by
    intro k hk; have := hpin.key_lt k hk; rw [f_defs, f_decls, f_globals] at this; simpa using this
  -- σ1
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
    exact (size_eq_of_find _ _ (fun k => by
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
  have hnk := Equiv.Ops.EntryBound.nextKey_le (Memory_stack_memory (pushMS s0.1.state_memory_stack)) 3 1 (by decide) hkeys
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
  · show vlive σ2 ≤ 36
    rw [hsz, ← hσ1]
    unfold vlive
    rw [Equiv.Bridge.allocStack_mem]
    have := Equiv.Ops.EntryBound.size_add_all_le (Vellvm.Semantics.Implementations.Memory.memory_bytes_to_bytes (some (Vellvm.Semantics.Interfaces.Provenance.next_provenance
      s0.1.state_provenance)) bytes) addr0 (Memory_stack_memory (pushMS s0.1.state_memory_stack))
    rw [Equiv.Sim.VInstr.memory_bytes_to_bytes_eq, List.length_map, hlen12] at this
    have hl : (IM.elements (Memory_stack_memory (pushMS s0.1.state_memory_stack))).length ≤ 24 := hlive
    rw [Equiv.Sim.VInstr.memory_bytes_to_bytes_eq]; exact Nat.le_trans this (by omega)

def dv4 : dvalue := DVALUE_Base (DVALUE_I 64 (Vellvm.Semantics.VellvmIntegers.repr
  (Vellvm.Semantics.Attributes.denote_int_syntax (Number.IntDecimal (Decimal.Pos Decimal.Nil.D4)))))
theorem atom_c4 (l : Vellvm.Semantics.Handlers.Local.local_env) : atomVal l (some i64) c4 = some dv4 := rfl
open Vellvm.Semantics.Operations.Gep in
def isSteps4 : EOUP (List (Z × Z)) → Bool
  | raise_ret (some [(k, sz)]) => k.toInt == 4 && sz.toInt == 1
  | _ => false
open Vellvm.Semantics.Operations.Gep in
theorem steps4_chk : isSteps4 (gep_steps (DTYPE_Base (DTYPE_I 8)) [dv4]) = true := by decide +kernel
open Vellvm.Semantics.Operations.Gep in
theorem steps4 : gep_steps (DTYPE_Base (DTYPE_I 8)) [dv4] = raise_ret (some [(4, 1)]) := by
  have h := steps4_chk
  revert h
  generalize gep_steps (DTYPE_Base (DTYPE_I 8)) [dv4] = r
  intro h
  match r, h with
  | raise_ret (some [(k, sz)]), h =>
    simp only [isSteps4, Bool.and_eq_true, beq_iff_eq] at h
    have hk : k = 4 := Equiv.Bridge.Num.Z_toInt_inj (by rw [h.1]; rfl)
    have hs : sz = 1 := Equiv.Bridge.Num.Z_toInt_inj (by rw [h.2]; rfl)
    subst hk hs; rfl
open Vellvm.Semantics.Operations.Gep in
theorem gepQ (addr : Z) (pr : _) (h0 : 0 < addr.toInt) (h1 : addr.toInt ≤ 1000) :
    ∃ a', a'.toInt = addr.toInt + 4 ∧
      eval_gep gfl (DTYPE_Base (DTYPE_I 8)) (DVALUE_Base (DVALUE_Pointer (addr, pr))) [dv4] =
        raise_ret (DVALUE_Base (DVALUE_Pointer (a', pr))) := by
  have e := Equiv.Ops.eval_gep_steps gfl (DTYPE_Base (DTYPE_I 8)) (addr, pr) [dv4] _ steps4
  have ht : gep_trunc_violated gfl [dv4] = false := by decide +kernel
  have ham : addr % Z.pow 2 gep_index_bits = addr := by
    apply Equiv.Bridge.Num.Z_toInt_inj
    have e : addr % Z.pow 2 gep_index_bits = Z.modulo addr (Z.pow 2 gep_index_bits) := rfl
    rw [e, Equiv.Bridge.Num.Z_modulo_toInt_of_nonneg _ _ (by rw [Equiv.Ops.pow64_toInt']; omega), Equiv.Ops.pow64_toInt']
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have hs4 : ∀ s ∈ ([(4, 1)] : List (Z × Z)), s.1.toInt = 4 ∧ s.2.toInt = 1 := by
    intro s hs; simp at hs; subst hs; exact ⟨rfl, rfl⟩
  have hp : ∀ j ≤ ([(4, 1)] : List (Z × Z)).length, (0:Int) ≤ (0 : Z).toInt + Equiv.Ops.vsum (([(4, 1)] : List (Z × Z)).take j) ∧
      (0 : Z).toInt + Equiv.Ops.vsum (([(4, 1)] : List (Z × Z)).take j) ≤ 4 := by
    intro j hj
    simp only [List.length_cons, List.length_nil] at hj
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hj with rfl | rfl <;> decide +kernel
  have hnusw := Equiv.Ops.nusw_ok_true [(4, 1)] addr 0 0 4
    (fun s hs => by have := hs4 s hs; omega) hp (by omega) (by omega) (by omega) (by omega) (by omega)
  have hnuw := Equiv.Ops.nuw_ok_true [(4, 1)] addr 0 0 4
    (fun s hs => by have := hs4 s hs; omega) hp (by decide) (by omega) (by omega) (by omega)
  have hviol : gep_flags_violated gfl addr [(4, 1)] = false := by
    have hne : Z.eqb addr 0 = false := by
      rw [Equiv.Bridge.Num.Z_eqb_toInt]; simp only [beq_eq_false_iff_ne]; show addr.toInt ≠ 0; omega
    simp only [gep_flags_violated, ham, hnusw, hnuw, hne, Bool.not_true, Bool.and_false, Bool.or_false]
    rfl
  rw [hviol, ht] at e
  refine ⟨_, ?_, e⟩
  show (addr + gep_offset [(4, 1)]).toInt = _
  rw [Z.toInt_add', Equiv.Ops.gep_offset_toInt]; rfl

theorem quiet_head {F : FTab} {x : VPos} {i : VInstrT} {c : code dtyp} (h : x.top.code = i :: c)
    (hq : quietI i = true) : ¬ Bad F x :=
  not_bad_of_quiet (fun i' c' h' => by rw [h] at h'; cases h'; exact hq)

theorem op_run (F : FTab) (id : raw_id) (op : exp dtyp) (md : List (metadata dtyp)) (va : Option _) (s : FusedS) (v : dvalue)
    (h : opVal (locals s) op = some (raise_ret v)) :
    RunsTo F (denote_instr ((IId id, INSTR_Op op), md) va) s () (withLocals s (Maps.add id v (locals s))) := by
  intro T O r _ k; exact VRun_instr_op r id op md va k s v h

theorem op_inv {q : mcfg dtyp} {F : FTab} {fr : VFrm} {id : raw_id} {op : exp dtyp} {md : List (metadata dtyp)}
    {c : code dtyp} {cs : List VCaller} {s : FusedS} {log : N → Option LogE} {y : VPos} {v : dvalue}
    (hc : fr.code = ((IId id, INSTR_Op op), md) :: c) (hv : opVal (locals s) op = some (raise_ret v))
    (h : VStep q F ⟨fr, cs, s, log⟩ y) :
    y = ⟨{ fr with code := c }, cs, withLocals s (Maps.add id v (locals s)), log⟩ := by
  obtain ⟨s', log', rfl, hr, hl⟩ := vstep_instr_inv hc rfl h
  cases (RunsTo.det hr (op_run F id op md fr.va s v hv)).2
  have e : log' = log := hl
  subst e; rfl

theorem hss16 : ((1 : N) * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp arrT).toNat = 16 := by decide +kernel
theorem hda16 : (declAlign arrT [al16]).toNat = 16 := by decide +kernel
theorem hacc4 : (accAlign i32 [al4]).toNat = 4 := by decide +kernel

theorem ss_arr : ((Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp arrT).toNat : Nat) = 16 := by decide +kernel

/-- The log entry of `%p`'s allocation at `addr`. -/
def leA (addr : Z) : LogE :=
  ⟨addr, 1 * Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp arrT, declAlign arrT [al16]⟩

theorem access_ok16 {F : FTab} {x : VPos} (a a' : Z) (aid : N)
    (hA : headAccess x = some (i32, accAlign i32 [al4], DTYPE_Base DTYPE_Pointer, qE))
    (hl : Maps.lookup qI (locals x.st) = some (DVALUE_Base (DVALUE_Pointer (a', some [aid]))))
    (hlog : x.log aid = some (leA a)) (h0 : 0 ≤ a.toInt) (h80 : a.toInt ≤ 80) (ha' : a'.toInt = a.toInt + 4) :
    ¬ BadAccess F x ∧ ¬ BadAlign F x := by
  have hev : EvalTo F (some (DTYPE_Base DTYPE_Pointer)) qE x.st (DVALUE_Base (DVALUE_Pointer (a', some [aid]))) :=
    fun r _ k => VRun_atom r _ _ k _ _ hl
  have hoff : a'.toInt - a.toInt = 4 := by omega
  refine ⟨?_, ?_⟩
  · rintro (⟨t, k, du, e, v, b, aid', hh, he, hp, hn⟩ | ⟨t, k, du, e, v, b, aid', le, hh, he, hp, hle, hn⟩)
    · rw [hA] at hh; cases hh
      cases EvalTo.det hev he
      cases hp
      apply hn; simp only; rw [ss_i32]; omega
    · rw [hA] at hh; cases hh
      cases EvalTo.det hev he
      cases hp
      rw [hlog] at hle; cases hle
      revert hn; simp only [leA, hoff]; decide +kernel
  · rintro ⟨t, k, du, e, v, b, aid', le, hh, he, hp, hle, hn⟩
    rw [hA] at hh; cases hh
    cases EvalTo.det hev he
    cases hp
    rw [hlog] at hle; cases hle
    apply hn; simp only [leA, hoff]
    exact ⟨by decide +kernel, by decide +kernel⟩

open Vellvm.Semantics.Operations.Gep in
theorem gepQ_step (F : FTab) (md : List (metadata dtyp)) (va : Option _) (s : FusedS)
    (a : Z) (pr : _) (hx : Maps.lookup pId (locals s) = some (DVALUE_Base (DVALUE_Pointer (a, pr))))
    (h0 : 0 < a.toInt) (h1 : a.toInt ≤ 1000) :
    ∃ a', a'.toInt = a.toInt + 4 ∧
      RunsTo F (denote_instr ((IId qI, INSTR_Op opQ), md) va) s ()
        (withLocals s (Maps.add qI (DVALUE_Base (DVALUE_Pointer (a', pr))) (locals s))) := by
  obtain ⟨a', ha', hg⟩ := gepQ a pr h0 h1
  refine ⟨a', ha', ?_⟩
  intro T O r _ k
  rw [denote_instr_op, bind_bind, denote_exp'_gep, bind_bind]
  refine (VRun_atom r (some (DTYPE_Base DTYPE_Pointer)) (EXP_Ident (ID_Local pId)) _ s _ hx).trans ?_
  simp only [Vellvm.Utils.ListUtil.map_monad, ITree.bind_eq, ITree.pure_eq, bind_bind, bind_ret_l]
  refine (VRun_atom r _ _ _ s _ (atom_c4 _)).trans ?_
  rw [hg, VRun_EOU_ret, lwrite_eq, bind_vis]
  refine (r.write _ _ _ s).trans (.of_eq ?_)
  simp only [bind_ret_l]

theorem nk16_le {A : Type} (mem : Vellvm.Utils.IntMaps.IM.t A)
    (hk : ∀ k, Vellvm.Utils.IntMaps.IM.find k mem ≠ none → k.toInt < 64) :
    (next_key_with_alignment mem 16).toInt ≤ 80 := by
  have := Equiv.Ops.EntryBound.nextKey_le mem 4 16 (by decide) (by intro k h; have := hk k h; push_cast; omega)
  have h4 : (16 : N).toNat = 16 := rfl
  rw [h4] at this; push_cast at this; omega

theorem runHypF3_flags23 : GlueF3.RunHypF3 s0_fidelity_flags23P := by
  have key : ∀ F x, Reach s0_fidelity_flags23P F x → ¬ Bad F x := by
    intro F x hx
    obtain ⟨fv, a, s0, x0, -, hVE, hs, hpin, hpa⟩ := hx
    rw [lower_s0_fidelity_flags23] at hVE hs hpin
    replace hs := hs.vsteps
    obtain ⟨va, s, rfl, hkeys, hlive⟩ := f_entry hVE hpin hpa
    obtain ⟨-, -, m0, m1, m2, m3, m4, m5, m6, m7, m8, m9, mT, hcode, hterm⟩ := f_facts
    -- positions 0-4: the five ops
    cases hs with
    | refl => exact quiet_head (by show fB0.blk_code = _; rw [hcode]) rfl
    | step h hs =>
    have e := op_inv (by show fB0.blk_code = _; rw [hcode]) (opA_val _) h; subst e
    cases hs with
    | refl => exact quiet_head rfl rfl
    | step h hs =>
    have e := op_inv rfl (opB_val _ (RMLaw.lookup_add_eq _ _ _)) h; subst e
    cases hs with
    | refl => exact quiet_head rfl rfl
    | step h hs =>
    have e := op_inv rfl (opC_val _ (RMLaw.lookup_add_eq _ _ _)) h; subst e
    cases hs with
    | refl => exact quiet_head rfl rfl
    | step h hs =>
    have e := op_inv rfl (opD_val _ (by rw [locals_withLocals, RMLaw.lookup_add_ne _ _ (by decide)]; exact RMLaw.lookup_add_eq _ _ _)) h; subst e
    cases hs with
    | refl => exact quiet_head rfl rfl
    | step h hs =>
    have e := op_inv rfl (opE_val _ (RMLaw.lookup_add_eq _ _ _)) h; subst e
    -- position 5: the alloca
    generalize hs5 : withLocals (withLocals (withLocals (withLocals (withLocals s _) _) _) _) _ = s5 at hs
    have hm5 : s5.1 = s.1 := by rw [← hs5]; rfl
    have hAl := alloca_al arrT 16 s5.1 rfl
    generalize haddr : next_key_with_alignment s5.1.state_memory_stack.Memory_stack_memory 16 = addr at hAl
    have hpos : 0 < addr.toInt := haddr ▸ Equiv.Sim.VMainF1.next_key_pos _ _
    have h80 : addr.toInt ≤ 80 := haddr ▸ nk16_le _ (hm5 ▸ hkeys)
    have hdvd : (16:Int) ∣ addr.toInt := haddr ▸ nk_dvd16 _
    generalize haid : Vellvm.Semantics.Interfaces.Provenance.next_provenance s5.1.state_provenance = aid at hAl
    generalize hσ1 : Equiv.Bridge.VState.allocStack _ aid addr
      (Vellvm.Utils.ListUtil.concat_acc (Vellvm.Utils.ListUtil.repeatN 1 (generate_poison_bytes arrT))) = σ1 at hAl
    let pv : dvalue := DVALUE_Base (DVALUE_Pointer (addr, some [aid]))
    let s6 := withLocals (σ1, s5.2) (Maps.add pId pv (locals s5))
    have hrunA : ∀ va, RunsTo F (denote_instr ((IId pId, INSTR_Alloca arrT [al16]), m5) va) s5 () s6 :=
      fun va => alloca_step F pId arrT [al16] m5 va rfl s5 σ1 pv hAl
    have hlp : Maps.lookup pId (locals s6) = some pv := RMLaw.lookup_add_eq _ _ _
    cases hs with
    | refl =>
      refine fun hb => ?_
      rcases hb with hb | hb | hb | hb
      · exact not_badAccess_of_none rfl hb
      · exact not_badInbounds_of_head rfl (by intros; simp) hb
      · exact not_badAlign_of_none rfl hb
      · obtain ⟨id, t, anns, md, c, n, h', hn, hno⟩ := hb
        cases h'
        have hn1 : n = 1 := hn
        subst hn1
        apply hno
        rw [hss16, hda16]
        have hl : vlive s5.1 ≤ 36 := hm5 ▸ hlive
        have ha : nextAddr s5.1 16 ≤ 80 := by
          unfold nextAddr; rw [show N.ofNat 16 = (16 : N) from rfl, haddr]; exact h80
        show AllocOk (vlive s5.1) 16 16 (nextAddr s5.1 16)
        unfold AllocOk BV Equiv.Ops.PlaceOk.B; omega
    | step h hs =>
    obtain ⟨s6', log6, rfl, hr6, hl6⟩ := vstep_instr_inv rfl rfl h
    cases (RunsTo.det hr6 (hrunA _)).2
    have hlog6 : log6 aid = some (leA addr) := by
      obtain ⟨n, v, base, aid', hn, hv, hp, rfl⟩ := hl6
      have hn1 : n = 1 := hn
      subst hn1
      rw [hlp] at hv; cases hv; cases hp
      simp [leA]
    -- position 6: the gep
    obtain ⟨a', ha', hrunG⟩ := gepQ_step F m6 (some va) s6 addr (some [aid]) hlp hpos (by omega)
    cases hs with
    | refl =>
      refine fun hb => ?_
      have hev : EvalTo F (some (DTYPE_Base DTYPE_Pointer)) (EXP_Ident (ID_Local pId)) s6 pv :=
        fun r _ k => VRun_atom r _ _ k _ _ hlp
      rcases hb with hb | hb | hb | hb
      · exact not_badAccess_of_none rfl hb
      · rcases hb with ⟨id, fl, t, du, e, idxs, md, c, v, vs, b, aid', le, steps, h', -, he, hp, hle, hlen, hidx, hst, hin⟩ |
          ⟨id, fl, t, du, e, idxs, md, c, b, vs, steps, h', -, he, -⟩
        · cases h'
          cases EvalTo.det hev he
          cases hp
          have hle' : log6 aid = some le := hle
          rw [hlog6] at hle'; cases hle'
          obtain _ | ⟨w, _ | ⟨w', vs⟩⟩ := vs <;> simp at hlen
          have hw : EvalTo F (some i64) c4 s6 w := hidx (i64, c4) w (by simp)
          have hw4 : EvalTo F (some i64) c4 s6 dv4 := fun r _ k => VRun_atom r _ _ k _ _ (atom_c4 _)
          cases EvalTo.det hw4 hw
          rw [steps4] at hst; cases hst
          revert hin; simp only [leA, Int.sub_self]; decide +kernel
        · cases h'
          have e := EvalTo.det hev he
          simp [pv, Equiv.Ops.vptr] at e
          have e2 := congrArg Prod.snd e
          injection e2 with e3
          cases e3
      · exact not_badAlign_of_none rfl hb
      · exact not_badBound_of_head rfl (by intros; simp) hb
    | step h hs =>
    obtain ⟨s7', log7, rfl, hr7, hl7⟩ := vstep_instr_inv rfl rfl h
    cases (RunsTo.det hr7 hrunG).2
    have e : log7 = log6 := hl7
    subst e
    generalize hs7 : withLocals s6 _ = s7 at hs
    have hq7 : Maps.lookup qI (locals s7) = some (DVALUE_Base (DVALUE_Pointer (a', some [aid]))) := by
      rw [← hs7]; exact RMLaw.lookup_add_eq _ _ _
    have hm7 : s7.1 = σ1 := by rw [← hs7]; rfl
    have hev7 : Maps.lookup eI (locals s7) = some vE := by
      rw [← hs7]; simp only [s6, locals_withLocals]
      rw [RMLaw.lookup_add_ne _ _ (by decide), RMLaw.lookup_add_ne _ _ (by decide), ← hs5, locals_withLocals]
      exact RMLaw.lookup_add_eq _ _ _
    -- position 7: the store
    cases hs with
    | refl =>
      refine fun hb => ?_
      rcases hb with hb | hb | hb | hb
      · exact (access_ok16 addr a' aid rfl hq7 hlog6 (by omega) h80 ha').1 hb
      · exact not_badInbounds_of_head rfl (by intros; simp) hb
      · exact (access_ok16 addr a' aid rfl hq7 hlog6 (by omega) h80 ha').2 hb
      · exact not_badBound_of_head rfl (by intros; simp) hb
    | step h hs =>
    obtain ⟨d, hd⟩ := vE_base
    have hown : ∀ i < (Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp i32).toNat,
        ∃ mb, read_byte_raw_mem (Equiv.Ops.memV s7.1) (Z.ofInt (a'.toInt + i)) = some (mb, some aid) := by
      intro i hi
      have hi4 : i < 4 := by have := ss_i32; omega
      rw [hm7, ← hσ1, Equiv.Ops.MainEntryF4.read_alloc]
      split
      · exact ⟨_, rfl⟩
      · rename_i hn
        exact absurd (by rw [Z.toInt_ofInt, Equiv.Ops.MainEntryF4.alloc_bytes_len, ss_arr]; omega) hn
    obtain ⟨σ2, hst⟩ := store_base (DTYPE_I 32) d s7.1 a' aid hown
    have hdv : (4:Int) ∣ a'.toInt := by rw [ha']; omega
    have hrunS : RunsTo F (denote_instr ((IVoid 0, INSTR_Store (i32, EXP_Ident (ID_Local eI)) (DTYPE_Base DTYPE_Pointer, qE) [al4]), m7) (some va)) s7 () (σ2, s7.2) := store_step F 0 i32 (DTYPE_Base DTYPE_Pointer) (EXP_Ident (ID_Local eI)) qE [al4] m7 (some va) s7 _ (a', some [aid]) σ2
      (by show Maps.lookup eI (locals s7) = _; rw [hev7, hd]) hq7 (hal4 a' aid hdv) hst
    obtain ⟨s8', log8, rfl, hr8, hl8⟩ := vstep_instr_inv rfl rfl h
    cases (RunsTo.det hr8 hrunS).2
    have e : log8 = _ := hl8
    subst e
    -- position 8: the load
    cases hs with
    | refl =>
      refine fun hb => ?_
      rcases hb with hb | hb | hb | hb
      · exact (access_ok16 addr a' aid rfl hq7 hlog6 (by omega) h80 ha').1 hb
      · exact not_badInbounds_of_head rfl (by intros; simp) hb
      · exact (access_ok16 addr a' aid rfl hq7 hlog6 (by omega) h80 ha').2 hb
      · exact not_badBound_of_head rfl (by intros; simp) hb
    | step h hs =>
    obtain ⟨s9, log9, rfl, -, -⟩ := vstep_instr_inv rfl rfl h
    -- position 9: the select
    cases hs with
    | refl => exact quiet_head rfl rfl
    | step h hs =>
    obtain ⟨s10, log10, rfl, -, -⟩ := vstep_instr_inv rfl rfl h
    -- position 10: the `ret`; no further step
    cases hs with
    | refl => exact not_bad_of_quiet (fun i c h => by cases h)
    | step h _ => exact absurd h (vstep_ret_nil rfl _ _ _ _ hterm)
  exact ⟨fun F x hx hb => key F x hx (.inl hb), fun F x hx hb => key F x hx (.inr (.inl hb)),
    fun F x hx hb => key F x hx (.inr (.inr (.inl hb))), fun F x hx hb => key F x hx (.inr (.inr (.inr hb)))⟩

end Equiv.Whole.RunHypF3Flags23
