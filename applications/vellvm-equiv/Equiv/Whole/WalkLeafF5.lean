import Equiv.Whole.RelF4Walk
import Equiv.Whole.InF5Facts
import Equiv.Sim.OpdF5
import Equiv.Sim.MemF5Helpers
import Equiv.Sim.VInstrFloat
import Equiv.Sim.InstrF5MemExamples

/-!
# `localsInLogG_leaf5`, the per-instruction leaf of F5's walk

`RelF4Walk.localsInLogG_leaf4` and its four per-instruction cases at F5's instructions, for
`WalkInstrF5.walk_step5_instr_gen`'s ok case (called from `walk_ok5` as `walk_ok4` calls
`localsInLogG_leaf4`, `RelF4Walk.lean:5903`). The statement is F4's binders, order and conclusion
(`LeafConcl4`, written out), with these changes and no other:

* the fragment premise `hF` is `Corr.instrOkD5 false …` (F5's operations, `memTyD5` memory types,
  `atomD5` operands) in place of `Corr.instrOkD4 false …`. The caller has it from
  `InF5Facts.instrOk_walk5`;
* `hsv`: the stored **value** is read by `OpdF5.atomVal5` (it may be a `float`/`double` literal), in
  place of `LocalsLive4.atomVal4`. Every **address** operand (`hld`'s and `hsv`'s `p`) stays at
  `atomVal4`: F5 adds no pointer atom, and `InstrF5Mem.VRun5_store_*` read the address by
  `atomVal4` and the value by `atomVal5`.

| F5 twin | F4 original (`RelF4Walk`) | change |
|---|---|---|
| `localsInLogG_leaf5` | `localsInLogG_leaf4` | `hF`, `hsv` (above) |
| `localsInLogG_leaf5_op` | `localsInLogG_leaf4_op` | `hF` |
| `localsInLogG_leaf5_alloca` | `localsInLogG_leaf4_alloca` | `hF` |
| `localsInLogG_leaf5_load` | `localsInLogG_leaf4_load` | `hF` |
| `localsInLogG_leaf5_store` | `localsInLogG_leaf4_store` | `hF`, `hsv` |
| `opLeaves5` / `opState5` / `opAids5` | `opLeaves4` / `opState4` / `opAids4` | `opOkD5 false` for `opOkD4 false` |
| `atomAids5` / `atomAids5L` | `atomAids4` / `atomAids4L` | `atomD5` for `atomD4` |
| `KeepS.atom5` / `KeepS.atom5L` | `KeepS.atom4` / `KeepS.atom4L` | `atomD5` for `atomD4` |
| `dvPtrs_mbtd5` / `load_keeps5` | `dvPtrs_mbtd` / `load_keeps` | `memTyD5` for `memTyD` |
| `store_run_inv5` | `store_run_inv` | value at `atomVal5` |

The F5-only cases: a `float`/`double` literal operand carries no aid and keeps the state (a pure
`EOU`, `OpdF5.denote_exp'_float`); the floating-point operations of `opOkD5` (`fadd`/`fsub`/`fmul`/
`fdiv`, `fneg`, `fcmp`, `fptrunc`/`fpext`/`fptoui`/`fptosi`/`uitofp`/`sitofp`, scalar `bitcast`)
read atoms and return a value without pointers; a `load` at a `float`/`double` leaf deserialises to
a value without pointers.

`KeepS.atom5`/`atom5L` are also proved (identically) in `LibIntrInvF5`.

**Status:** proved, no `sorry`; `localsInLogG_leaf5` depends only on `propext`, `Classical.choice`
and `Quot.sound`. The proofs are F4's (`RelF4Walk`) at `atomD5`/`opOkD5`/`memTyD5`, plus section
`Helpers5` (no pointer in a float literal, `eval_fop`, `eval_fneg`, `eval_fcmp`, F5's `bitcast`,
and `dvPtrs_mbtd5` at the `float`/`double` leaves). Rule 6 is in section `Examples`.

-/

open Equiv.Whole.RelF4 Equiv.Whole.GlueF1
open Equiv.Bridge (PtrMap TyRel ValRel MemMap PtrRel)
open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.TopLevel Vellvm.Syntax.TypToDtyp
open Equiv.Sim.VInstr Equiv.Sim.Instr LLVM2Lean.IR FVM Equiv.Whole.Glue
open Equiv.Whole.RunHypF3 (VPos SegAt)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false

namespace Equiv.Whole.WalkLeafF5

/-! ## Helpers: F5's float operands and results carry no pointer -/

section Helpers5
open Vellvm.Semantics.MemoryBytes Vellvm.Semantics.EOU Equiv.Whole.RelF3 Vellvm.Semantics.VellvmIntegers
set_option linter.unusedSimpArgs false

/-- **Deserialising at an F5 memory type yields no pointer** (`RelF4.dvPtrs_mbtd` at `memTyD5`:
the new leaves `float`/`double` deserialise to a float, a double or poison). -/
theorem dvPtrs_mbtd5 (dbs : List memory_byte) (dt : dtyp) (hd : Equiv.Corr.memTyD5 dt = true)
    (v : dvalue) (h : memory_bytes_to_dvalue dbs dt = raise_ret v) : dvPtrs v = [] := by
  revert dbs dt hd v h; intro dbs dt
  induction dbs, dt using memory_bytes_to_dvalue.induct
    (motive1 := fun np pad off dts dbs => Equiv.Corr.memTyD5L dts = true → ∀ vs,
      memory_bytes_to_dvalue.list_memory_bytes_to_dvalue np pad off dts dbs = raise_ret vs → dvPtrs.dvPtrsL vs = [])
    (motive3 := fun np s t n off dbs => Equiv.Corr.memTyD5 t = true → ∀ vs,
      memory_bytes_to_dvalue.array_elts_to_dvalue np s t n off dbs = raise_ret vs → dvPtrs.dvPtrsL vs = [])
    (motive4 := fun np s t ssz n off dbs => Equiv.Corr.memTyD5 t = true → ∀ vs,
      memory_bytes_to_dvalue.array_elts_to_dvalue_go np s t ssz n off dbs = raise_ret vs → dvPtrs.dvPtrsL vs = [])
  with
  | case1 => rename_i h; rw [memory_bytes_to_dvalue.list_memory_bytes_to_dvalue.eq_def] at h; cases h; rfl
  | case2 np pad off dbs dt dts _ _ _ _ _ _ ihf ihr =>
    rename_i hm vs h
    simp only [Corr.memTyD5L, Bool.and_eq_true] at hm
    rw [memory_bytes_to_dvalue.list_memory_bytes_to_dvalue.eq_def] at h
    simp only at h
    obtain ⟨f, hf, h⟩ := eou_bind_ret h
    obtain ⟨r, hr, h⟩ := eou_bind_ret h
    cases h
    simp only [dvPtrs.dvPtrsL, List.append_eq_nil_iff]
    refine ⟨?_, ihr hm.2 r hr⟩
    rcases ite_ret hf with rfl | hf
    · exact dvPtrs_poison _
    · exact ihf hm.1 f hf
  | case3 dbs b =>
    intro hm v h
    rw [memory_bytes_to_dvalue.eq_def] at h
    simp only at h
    cases hb : memory_bytes_to_dvalue_base (Vellvm.Utils.ListUtil.take (Vellvm.Semantics.Interfaces.Sizeof.store_size_dtyp (DTYPE_Base b)) dbs) b with
    | raise_ret x =>
      rw [hb] at h; cases h
      cases b with
      | DTYPE_I sz =>
        simp only [memory_bytes_to_dvalue_base, absorb_pois, catch_pois] at hb
        obtain ⟨y, -, hy⟩ := eou_bind_ret hb
        cases y <;> cases hy <;> rfl
      | DTYPE_FP fp =>
        cases fp <;> simp [Corr.memTyD5] at hm <;>
        · simp only [memory_bytes_to_dvalue_base, absorb_pois, catch_pois] at hb
          obtain ⟨y, -, hy⟩ := eou_bind_ret hb
          cases y <;> cases hy <;> rfl
      | _ => simp [Corr.memTyD5] at hm
    | _ => rw [hb] at h; cases h
  | case4 dbs vec sz t off hps =>
    intro hm v h
    rw [memory_bytes_to_dvalue.eq_def] at h
    simp only [hps] at h
    cases h; exact dvPtrs_poison _
  | case5 dbs vec sz t off b rest tb m hpk hps =>
    intro hm v h
    rw [memory_bytes_to_dvalue.eq_def] at h
    simp only [hps, hpk] at h
    cases h; exact dvPtrs_canon_nil (dvPtrs_packedL _ _ _ _)
  | case6 dbs vec sz t off b rest hpk _ hps ih =>
    intro hm v h
    rw [memory_bytes_to_dvalue.eq_def] at h
    simp only [hps, hpk] at h
    obtain ⟨es, hes, h⟩ := eou_bind_ret h
    cases h
    exact dvPtrs_canon_nil (ih (Equiv.Sim.MemF5Helpers.memTyD5_arr hm) es hes)
  | case7 dbs pk fs off hps =>
    intro hm v h
    rw [memory_bytes_to_dvalue.eq_def] at h
    simp only [hps] at h
    cases h; exact dvPtrs_poison _
  | case8 dbs pk fs off b rest _ hps ih =>
    intro hm v h
    rw [memory_bytes_to_dvalue.eq_def] at h
    simp only [hps] at h
    have hfs : Corr.memTyD5L fs = true := by
      cases pk with
      | true => simp [Corr.memTyD5] at hm
      | false => simp only [Corr.memTyD5, Bool.and_eq_true] at hm; exact hm.2
    cases hl : memory_bytes_to_dvalue.list_memory_bytes_to_dvalue off
        (if pk = true then none else some (Vellvm.Semantics.Interfaces.Sizeof.max_preferred_dtyp_alignment fs)) 0 fs dbs with
    | raise_ret es =>
      rw [hl] at h
      cases h
      exact dvPtrs_canon_nil (ih hfs es hl)
    | _ => rw [hl] at h; cases h
  | case9 np st t n off dbs _ ih =>
    rename_i hm vs h
    exact ih hm vs (by unfold memory_bytes_to_dvalue.array_elts_to_dvalue at h; exact h)
  | case10 =>
    rename_i h; rw [memory_bytes_to_dvalue.array_elts_to_dvalue_go.eq_def] at h; cases h; rfl
  | case11 np st t ssz off dbs n ihe ihr =>
    rename_i hm vs h
    rw [memory_bytes_to_dvalue.array_elts_to_dvalue_go.eq_def] at h
    simp only at h
    obtain ⟨f, hf, h⟩ := eou_bind_ret h
    obtain ⟨r, hr, h⟩ := eou_bind_ret h
    cases h
    simp only [dvPtrs.dvPtrsL, List.append_eq_nil_iff]
    refine ⟨?_, ihr hm r hr⟩
    rcases ite_ret hf with rfl | hf
    · exact dvPtrs_poison _
    · exact ihe hm f hf

theorem atomD5_of_atomD {gl : List global_id} {e : exp dtyp} (h : Equiv.Corr.atomD e = true) :
    Equiv.Corr.atomD5 gl e = true :=
  Equiv.Corr.LowerF5.atomD5_of_atomD3 gl e (Equiv.Corr.atomD3_of_atomD2 e (Equiv.Corr.atomD2_of_atomD h))

/-- A floating-point literal denotes a float or a double. -/
theorem float_lit_np (dt : dtyp) (f : float_syntax) (v : dvalue)
    (h : denote_float_syntax_as_float dt f = raise_ret v) : dvAids v = [] := by
  unfold denote_float_syntax_as_float at h
  eou_peel <;> subst h <;> rfl

theorem conv_atom5 {gl : List global_id} {cv : conversion_type} {t t' : dtyp} {a : exp dtyp}
    (hF : Equiv.Corr.opOkD5 false gl (OP_Conversion cv t a t') = true) : Equiv.Corr.atomD5 gl a = true := by
  unfold Equiv.Corr.opOkD5 at hF
  simp only [Bool.or_eq_true] at hF
  rcases hF with hF | hF
  · cases cv <;> try (rename_i c; cases c)
    all_goals simp [Equiv.Corr.opOkD] at hF
    all_goals exact atomD5_of_atomD hF.1.2
  · split at hF <;> simp_all

theorem fbinop_atoms5 {gl : List global_id} {fop : fbinop} {fm : List fast_math} {t : dtyp} {a b : exp dtyp}
    (hF : Equiv.Corr.opOkD5 false gl (OP_FBinop fop fm t a b) = true) :
    Equiv.Corr.atomD5 gl a = true ∧ Equiv.Corr.atomD5 gl b = true := by
  simp [Equiv.Corr.opOkD5, Equiv.Corr.opOkD] at hF
  exact ⟨by simp_all, by simp_all⟩

theorem fneg_atom5 {gl : List global_id} {fm : List fast_math} {t : dtyp} {a : exp dtyp}
    (hF : Equiv.Corr.opOkD5 false gl (OP_Fneg fm (t, a)) = true) : Equiv.Corr.atomD5 gl a = true := by
  simp [Equiv.Corr.opOkD5, Equiv.Corr.opOkD] at hF
  simp_all

theorem fcmp_atoms5 {gl : List global_id} {c : fcmp} {fm : List fast_math} {t : dtyp} {a b : exp dtyp}
    (hF : Equiv.Corr.opOkD5 false gl (OP_FCmp c fm t a b) = true) :
    Equiv.Corr.atomD5 gl a = true ∧ Equiv.Corr.atomD5 gl b = true := by
  simp [Equiv.Corr.opOkD5, Equiv.Corr.opOkD] at hF
  exact ⟨by simp_all, by simp_all⟩

theorem eval_fop_base_np (fop : fbinop) (a b r : dvalue_base)
    (h : eval_fop_base fop a b = raise_ret r) : ∀ p, r ≠ DVALUE_Pointer p := by
  unfold eval_fop_base at h
  split at h
  · cases fop <;> simp only [float_op] at h <;> eou_peel <;> subst h <;> intro p hh <;> cases hh
  · cases fop <;> simp only [double_op] at h <;> eou_peel <;> subst h <;> intro p hh <;> cases hh
  all_goals (eou_peel <;> subst h <;> intro p hh <;> cases hh)

theorem eval_fop_np (fop : fbinop) (dt : dtyp) (v1 v2 r : dvalue)
    (h : eval_fop fop dt v1 v2 = raise_ret r) : dvAids r = [] := by
  unfold eval_fop at h
  split at h
  · split at h
    · dsimp only at h; split at h
      · obtain ⟨_, -, h⟩ := eou_bind_ret h
        obtain ⟨_, -, h⟩ := eou_bind_ret h
        obtain ⟨ans, hl, h⟩ := eou_bind_ret h
        cases h
        refine dvAids_canon_base fun b hb => ?_
        obtain ⟨e, -, he⟩ := vec_loop_mem hl b hb
        exact eval_fop_base_np fop _ _ b he
      · cases h
    · cases h
  · split at h
    · obtain ⟨b, hb, rfl⟩ := eou_map_ret h
      exact dvAids_base (eval_fop_base_np fop _ _ b hb)
    · cases h

theorem eval_fneg_base_np (a r : dvalue_base) (h : eval_fneg_base a = raise_ret r) :
    ∀ p, r ≠ DVALUE_Pointer p := by
  unfold eval_fneg_base at h
  split at h <;> (eou_peel <;> subst h <;> intro p hh <;> cases hh)

theorem eval_fneg_np (dt : dtyp) (v r : dvalue) (h : eval_fneg dt v = raise_ret r) : dvAids r = [] := by
  unfold eval_fneg at h
  split at h
  · obtain ⟨b, hb, rfl⟩ := eou_map_ret h
    exact dvAids_base (eval_fneg_base_np _ b hb)
  · obtain ⟨_, -, h⟩ := eou_bind_ret h
    obtain ⟨ans, hl, h⟩ := eou_bind_ret h
    cases h
    refine dvAids_canon_base fun b hb => ?_
    obtain ⟨e, -, he⟩ := map_monad_EOU_mem _ _ _ hl b hb
    exact eval_fneg_base_np _ b he
  · cases h

theorem float_cmp_np (c : fcmp) (x y : ll_float) : ∀ p, float_cmp c x y ≠ DVALUE_Pointer p := by
  intro p; unfold float_cmp; cases c <;> dsimp only <;> split <;> nofun

theorem double_cmp_np (c : fcmp) (x y : ll_double) : ∀ p, double_cmp c x y ≠ DVALUE_Pointer p := by
  intro p; unfold double_cmp; cases c <;> dsimp only <;> split <;> nofun

theorem eval_fcmp_base_np (c : fcmp) (a b r : dvalue_base)
    (h : eval_fcmp_base c a b = raise_ret r) : ∀ p, r ≠ DVALUE_Pointer p := by
  unfold eval_fcmp_base at h
  split at h
  · eou_peel; subst h; exact float_cmp_np c _ _
  · eou_peel; subst h; exact double_cmp_np c _ _
  all_goals (eou_peel <;> subst h <;> intro p hh <;> cases hh)

theorem eval_fcmp_np (c : fcmp) (dt : dtyp) (v1 v2 r : dvalue)
    (h : eval_fcmp c dt v1 v2 = raise_ret r) : dvAids r = [] := by
  unfold eval_fcmp at h
  split at h
  · split at h
    · dsimp only at h; split at h
      · obtain ⟨_, -, h⟩ := eou_bind_ret h
        obtain ⟨_, -, h⟩ := eou_bind_ret h
        obtain ⟨ans, hl, h⟩ := eou_bind_ret h
        cases h
        refine dvAids_canon_base fun b hb => ?_
        obtain ⟨e, -, he⟩ := vec_loop_mem hl b hb
        exact eval_fcmp_base_np c _ _ b he
      · cases h
    · cases h
  · split at h
    · obtain ⟨b, hb, rfl⟩ := eou_map_ret h
      exact dvAids_base (eval_fcmp_base_np c _ _ b hb)
    · cases h

/-- F5's `bitcast` (`fpBitcast`: `i32`/`float`, `i64`/`double`) deserialises at a memory type. -/
theorem bitcastV_np {gl : List global_id} {t t' : dtyp} {a : exp dtyp} {a1 r : dvalue}
    (hF : Equiv.Corr.opOkD5 false gl (OP_Conversion CONV_Bitcast t a t') = true)
    (hr : Equiv.Sim.VInstrFloat.bitcastV t a1 t' = raise_ret r) : dvAids r = [] := by
  simp [Equiv.Corr.opOkD5, Equiv.Corr.opOkD] at hF
  have hm : Equiv.Corr.memTyD5 t' = true ∧ dtyp_eqb t t' = false := by
    revert hF; unfold Equiv.Corr.fpBitcast
    split <;> (intro h; first | exact ⟨by decide, by decide⟩ | simp at h)
  unfold Equiv.Sim.VInstrFloat.bitcastV at hr
  rw [hm.2] at hr
  simp only [Bool.false_eq_true, ↓reduceIte] at hr
  split at hr
  · obtain ⟨bs, -, hr⟩ := eou_bind_ret hr
    exact dvAids_nil_of_dvPtrs (by rw [dvPtrs_mbtd5 bs t' hm.1 r hr]; simp)
  · cases hr

end Helpers5

/-! ## Atoms of F5 keep the state, and their aids come from the operands -/

section Atoms5
open Vellvm.Semantics.EOU Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Intrinsics
open Equiv.Sim.InstrF2 Equiv.Whole.RelF3 Vellvm.Semantics.VellvmIntegers
set_option linter.unusedSimpArgs false

mutual
/-- **An F5 atom keeps Vellvm's state** (`RelF4.KeepS.atom4` at `atomD5`). -/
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
/-- `KeepS.atom5` over a list (`RelF4.KeepS.atom4L` at `atomD5L`). -/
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

open Equiv.Whole.RelF3 in
mutual
/-- **The aids of an F5 atom's value** (`RelF4.atomAids4` at `atomD5`): each is an aid of a local
the atom mentions, or of a `@g`'s genv pointer. -/
theorem atomAids5 (ctx : CallE ~> CFGtop) (q : mcfg dtyp) (x : VPos) (hgp : GlobPtrs q x) (dt : dtyp)
    (e : exp dtyp) (h : Equiv.Corr.atomD5 (Equiv.Corr.globNamesD q) e = true) (s1 : FusedS) (v : dvalue)
    (hev : TauTo (VRun ctx (denote_exp' (some dt) e) x.st) (Ret (s1, v))) :
    ∀ aid ∈ dvAids v, AidOrig q x (fun y => Equiv.Corr.mentionsD y e) aid := by
  intro aid ha
  cases e with
  | EXP_Ident i =>
    cases i with
    | ID_Global g =>
      rw [Equiv.Sim.Call.denote_exp'_global] at hev
      have hg : g ∈ Equiv.Corr.globNamesD q := by
        simpa [Equiv.Corr.atomD5] using h
      exact aidOrig_global hgp hg (vrun_gread_ret hev) _ ha
    | ID_Local y =>
      rw [denote_exp'_local] at hev
      exact .inl ⟨y, v, vrun_lread_ret hev, by simp [Equiv.Corr.mentionsD], ha⟩
  | EXP_Integer n =>
    rw [denote_exp'_int] at hev
    obtain ⟨hr, -⟩ := vrun_eou_ret hev
    rw [dvAids_nil_of_dvPtrs (by rw [dvPtrs_int _ _ _ hr]; simp)] at ha; cases ha
  | EXP_Float f =>
    rw [Equiv.Sim.OpdF5.denote_exp'_float] at hev
    obtain ⟨hr, -⟩ := vrun_eou_ret hev
    rw [float_lit_np _ _ _ hr] at ha; cases ha
  | EXP_Bool b =>
    cases b
    · rw [denote_exp'_false] at hev; obtain ⟨rfl, -⟩ := vrun_ret_ret hev; simp [dvAids] at ha
    · rw [denote_exp'_true] at hev; obtain ⟨rfl, -⟩ := vrun_ret_ret hev; simp [dvAids] at ha
  | EXP_Null =>
    rw [Equiv.Sim.InstrF3.denote_exp'_null] at hev; obtain ⟨rfl, -⟩ := vrun_ret_ret hev
    rw [dvAids_nil_of_dvPtrs (by intro p hp; simp [dvPtrs] at hp; subst hp; rfl)] at ha; cases ha
  | EXP_Zero_initializer =>
    rw [denote_exp'_zero] at hev
    obtain ⟨hr, -⟩ := vrun_eou_ret hev
    rw [dvAids_nil_of_dvPtrs (dvPtrs_default _ _ hr)] at ha; cases ha
  | EXP_Undef => rw [denote_exp'_undef] at hev; obtain ⟨rfl, -⟩ := vrun_ret_ret hev; rw [dvAids_poison] at ha; cases ha
  | EXP_Poison => rw [denote_exp'_poison] at hev; obtain ⟨rfl, -⟩ := vrun_ret_ret hev; rw [dvAids_poison] at ha; cases ha
  | EXP_Struct es =>
    rw [denote_exp'_struct] at hev
    obtain ⟨s', vs, h1, h2⟩ := vrun_bind_ret hev
    obtain ⟨rfl, -⟩ := vrun_ret_ret h2
    obtain ⟨w, hw, ha⟩ := aid_canon ha
    exact (atomAids5L ctx q x hgp es (by simpa [Equiv.Corr.atomD5] using h) s' vs h1 w hw aid ha).mono
      (fun y hy => by simpa [Equiv.Corr.mentionsD] using hy)
  | EXP_Array es =>
    rw [denote_exp'_array] at hev
    obtain ⟨s', vs, h1, h2⟩ := vrun_bind_ret hev
    obtain ⟨rfl, -⟩ := vrun_ret_ret h2
    obtain ⟨w, hw, ha⟩ := aid_canon ha
    exact (atomAids5L ctx q x hgp es (by simpa [Equiv.Corr.atomD5] using h) s' vs h1 w hw aid ha).mono
      (fun y hy => by simpa [Equiv.Corr.mentionsD] using hy)
  | EXP_Vector es =>
    rw [denote_exp'_vector] at hev
    obtain ⟨s', vs, h1, h2⟩ := vrun_bind_ret hev
    obtain ⟨rfl, -⟩ := vrun_ret_ret h2
    obtain ⟨w, hw, ha⟩ := aid_canon ha
    exact (atomAids5L ctx q x hgp es (by simpa [Equiv.Corr.atomD5] using h) s' vs h1 w hw aid ha).mono
      (fun y hy => by simpa [Equiv.Corr.mentionsD] using hy)
  | EXP_Cstring es =>
    rw [denote_exp'_cstring] at hev
    obtain ⟨s', vs, h1, h2⟩ := vrun_bind_ret hev
    obtain ⟨rfl, -⟩ := vrun_ret_ret h2
    simp only [dvAids] at ha
    obtain ⟨w, hw, ha⟩ := mem_dvAidsL_iff.1 ha
    exact (atomAids5L ctx q x hgp es (by simpa [Equiv.Corr.atomD5] using h) s' vs h1 w hw aid ha).mono
      (fun y hy => by simpa [Equiv.Corr.mentionsD] using hy)
  | _ => simp [Equiv.Corr.atomD5, Equiv.Corr.atomD] at h
/-- `atomAids5` over a list (`RelF4.atomAids4L` at `atomD5L`). -/
theorem atomAids5L (ctx : CallE ~> CFGtop) (q : mcfg dtyp) (x : VPos) (hgp : GlobPtrs q x)
    (es : List (dtyp × exp dtyp)) (h : Equiv.Corr.atomD5L (Equiv.Corr.globNamesD q) es = true)
    (s1 : FusedS) (vs : List dvalue)
    (hev : TauTo (VRun ctx (Vellvm.Utils.ListUtil.map_monad (fun te => denote_exp' (some te.1) te.2) es) x.st)
      (Ret (s1, vs))) :
    ∀ w ∈ vs, ∀ aid ∈ dvAids w, AidOrig q x (fun y => Equiv.Corr.mentionsDL y es) aid := by
  match es, h with
  | [], _ =>
    simp only [Vellvm.Utils.ListUtil.map_monad, ITree.pure_eq] at hev
    obtain ⟨rfl, -⟩ := vrun_ret_ret hev
    intro w hw; cases hw
  | (t, e) :: es, h =>
    simp only [Equiv.Corr.atomD5L, Bool.and_eq_true] at h
    simp only [Vellvm.Utils.ListUtil.map_monad, ITree.bind_eq, ITree.pure_eq] at hev
    obtain ⟨s', a, h1, h2⟩ := vrun_bind_ret hev
    have hs' := KeepS.atom5 ctx _ t e h.1.2 _ _ _ h1; subst hs'
    obtain ⟨s'', as, h3, h4⟩ := vrun_bind_ret h2
    obtain ⟨rfl, -⟩ := vrun_ret_ret h4
    intro w hw aid ha
    rcases List.mem_cons.1 hw with rfl | hw
    · exact (atomAids5 ctx q x hgp t e h.1.2 _ _ h1 aid ha).mono
        (fun y hy => by simp [Equiv.Corr.mentionsDL, hy])
    · exact (atomAids5L ctx q x hgp es h.2 _ _ h3 w hw aid ha).mono
        (fun y hy => by simp [Equiv.Corr.mentionsDL, hy])
end

end Atoms5

/-! ## F5 operations (`opOkD5 false`) -/

section Ops5
open Vellvm.Semantics.EOU Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Intrinsics
open Equiv.Sim.InstrF2 Equiv.Whole.RelF3 Vellvm.Semantics.VellvmIntegers
set_option linter.unusedSimpArgs false

/-- **The state half of `opLeaves5`** (`RelF4.opState4` at `opOkD5 false`): an F5 pure operation
returns in the state it started from. -/
theorem opState5 (ctx : CallE ~> CFGtop) (gl : List global_id) (op : exp dtyp) (s s1 : FusedS)
    (v : dvalue) (hF : Equiv.Corr.opOkD5 false gl op = true)
    (hev : TauTo (VRun ctx (denote_exp' none op) s) (Ret (s1, v))) : s1 = s := by
  have A := fun dt e (h : Equiv.Corr.atomD5 gl e = true) => KeepS.atom5 ctx gl dt e h
  have D := fun e (h : Equiv.Corr.atomD e = true) => atomD5_of_atomD (gl := gl) h
  refine (?_ : KeepS ctx (denote_exp' none op)) s s1 v hev
  cases op with
  | OP_IBinop iop t a b =>
    have ⟨ha, hb⟩ : Equiv.Corr.atomD5 gl a = true ∧ Equiv.Corr.atomD5 gl b = true := by
      simp only [Equiv.Corr.opOkD5, Equiv.Corr.opOkD, Bool.or_eq_true, Bool.and_eq_true] at hF
      rcases hF with ⟨⟨_, ha⟩, hb⟩ | ⟨⟨_, ha⟩, hb⟩
      · exact ⟨D _ ha, D _ hb⟩
      · exact ⟨ha, hb⟩
    rw [denote_exp'_ibinop]
    exact KeepS.bind (A _ _ ha) fun _ => KeepS.bind (A _ _ hb) fun _ => KeepS.eou ctx _
  | OP_ICmp ss c t a b =>
    have ⟨ha, hb⟩ : Equiv.Corr.atomD5 gl a = true ∧ Equiv.Corr.atomD5 gl b = true := by
      simp only [Equiv.Corr.opOkD5, Equiv.Corr.opOkD, Bool.or_eq_true, Bool.and_eq_true] at hF
      rcases hF with ⟨⟨_, ha⟩, hb⟩ | ⟨⟨_, ha⟩, hb⟩
      · exact ⟨D _ ha, D _ hb⟩
      · exact ⟨ha, hb⟩
    rw [denote_exp'_icmp]
    exact KeepS.bind (A _ _ ha) fun _ => KeepS.bind (A _ _ hb) fun _ => KeepS.eou ctx _
  | OP_Conversion cv t a t' =>
    have ha := conv_atom5 hF
    cases cv with
    | CONV_Pure c =>
      rw [denote_exp'_conv]
      exact KeepS.bind (A _ _ ha) fun _ => KeepS.eou ctx _
    | CONV_Bitcast =>
      rw [Equiv.Sim.VInstrFloat.denote_exp'_bitcast]
      exact KeepS.bind (A _ _ ha) fun _ => KeepS.eou ctx _
    | CONV_Impure c => simp [Equiv.Corr.opOkD5, Equiv.Corr.opOkD] at hF
  | OP_FBinop fop fm t a b =>
    have ⟨ha, hb⟩ := fbinop_atoms5 hF
    rw [Equiv.Sim.VInstrFloat.denote_exp'_fbinop]
    exact KeepS.bind (A _ _ ha) fun _ => KeepS.bind (A _ _ hb) fun _ => KeepS.eou ctx _
  | OP_Fneg fm ta =>
    obtain ⟨t, a⟩ := ta
    have ha := fneg_atom5 hF
    rw [Equiv.Sim.VInstrFloat.denote_exp'_fneg]
    exact KeepS.bind (A _ _ ha) fun _ => KeepS.eou ctx _
  | OP_FCmp c fm t a b =>
    have ⟨ha, hb⟩ := fcmp_atoms5 hF
    rw [Equiv.Sim.VInstrFloat.denote_exp'_fcmp]
    exact KeepS.bind (A _ _ ha) fun _ => KeepS.bind (A _ _ hb) fun _ => KeepS.eou ctx _
  | OP_Select fm c x y =>
    obtain ⟨tc, c⟩ := c; obtain ⟨tx, x⟩ := x; obtain ⟨ty, y⟩ := y
    have ⟨hc, hx, hy⟩ : Equiv.Corr.atomD5 gl c = true ∧ Equiv.Corr.atomD5 gl x = true ∧
        Equiv.Corr.atomD5 gl y = true := by
      simp only [Equiv.Corr.opOkD5, Equiv.Corr.opOkD, Equiv.Corr.intAtomD, Equiv.Corr.tatomD5,
        Bool.or_eq_true, Bool.and_eq_true] at hF
      rcases hF with ⟨⟨⟨⟨_, _⟩, hc⟩, _, hx⟩, _, hy⟩ | ⟨⟨⟨⟨_, _⟩, hc⟩, _, hx⟩, _, hy⟩
      · exact ⟨D _ hc, D _ hx, D _ hy⟩
      · exact ⟨hc, hx, hy⟩
    rw [denote_exp'_select]
    exact KeepS.bind (A _ _ hc) fun _ => KeepS.bind (A _ _ hx) fun _ =>
      KeepS.bind (A _ _ hy) fun _ => KeepS.eou ctx _
  | OP_ExtractValue x idxs =>
    obtain ⟨tx, x⟩ := x
    have hx : Equiv.Corr.atomD5 gl x = true := by
      simp only [Equiv.Corr.opOkD5, Equiv.Corr.opOkD, Equiv.Corr.tatomD5, Bool.or_eq_true,
        Bool.and_eq_true, Bool.false_eq_true, false_or] at hF
      exact hF.2
    rw [denote_exp'_extractvalue]
    exact KeepS.bind (A _ _ hx) fun _ => KeepS.eou ctx _
  | OP_InsertValue x e idxs =>
    obtain ⟨tx, x⟩ := x; obtain ⟨te, e⟩ := e
    have ⟨hx, he⟩ : Equiv.Corr.atomD5 gl x = true ∧ Equiv.Corr.atomD5 gl e = true := by
      simp only [Equiv.Corr.opOkD5, Equiv.Corr.opOkD, Equiv.Corr.tatomD5, Bool.or_eq_true,
        Bool.and_eq_true, Bool.false_eq_true, false_or] at hF
      exact ⟨hF.1.2, hF.2.2⟩
    rw [denote_exp'_insertvalue]
    exact KeepS.bind (A _ _ hx) fun _ => KeepS.bind (A _ _ he) fun _ => KeepS.eou ctx _
  | OP_ExtractElement x i =>
    obtain ⟨tx, x⟩ := x; obtain ⟨ti, i⟩ := i
    have ⟨hx, hi⟩ : Equiv.Corr.atomD5 gl x = true ∧ Equiv.Corr.atomD5 gl i = true := by
      simp only [Equiv.Corr.opOkD5, Equiv.Corr.opOkD, Equiv.Corr.tatomD5, Bool.or_eq_true,
        Bool.and_eq_true, Bool.false_eq_true, false_or] at hF
      exact ⟨hF.1.1.2.2, hF.2⟩
    rw [denote_exp'_extractelement]
    exact KeepS.bind (A _ _ hx) fun _ => KeepS.bind (A _ _ hi) fun _ => KeepS.eou ctx _
  | OP_InsertElement x e i =>
    obtain ⟨tx, x⟩ := x; obtain ⟨te, e⟩ := e; obtain ⟨ti, i⟩ := i
    have ⟨hx, he, hi⟩ : Equiv.Corr.atomD5 gl x = true ∧ Equiv.Corr.atomD5 gl e = true ∧
        Equiv.Corr.atomD5 gl i = true := by
      simp only [Equiv.Corr.opOkD5, Equiv.Corr.opOkD, Equiv.Corr.tatomD5, Bool.or_eq_true,
        Bool.and_eq_true, Bool.false_eq_true, false_or] at hF
      exact ⟨hF.1.1.1.2.2, hF.1.1.2.2, hF.2⟩
    rw [denote_exp'_insertelement]
    exact KeepS.bind (A _ _ hx) fun _ => KeepS.bind (A _ _ he) fun _ =>
      KeepS.bind (KeepS.eou ctx _) fun _ => KeepS.bind (A _ _ hi) fun _ => KeepS.eou ctx _
  | OP_ShuffleVector x y mk =>
    obtain ⟨tx, x⟩ := x; obtain ⟨ty, y⟩ := y; obtain ⟨tm, mk⟩ := mk
    have ⟨hx, hy, hm⟩ : Equiv.Corr.atomD5 gl x = true ∧ Equiv.Corr.atomD5 gl y = true ∧
        Equiv.Corr.atomD5 gl mk = true := by
      simp only [Equiv.Corr.opOkD5, Equiv.Corr.opOkD, Equiv.Corr.tatomD5, Bool.or_eq_true,
        Bool.and_eq_true, Bool.false_eq_true, false_or] at hF
      exact ⟨hF.1.1.1.2.2, hF.1.1.2.2, hF.2⟩
    rw [denote_exp'_shuffle]
    exact KeepS.bind (A _ _ hx) fun _ => KeepS.bind (A _ _ hy) fun _ =>
      KeepS.bind (A _ _ hm) fun _ => KeepS.eou ctx _
  | OP_GetElementPtr fl t p idxs =>
    obtain ⟨tp, p⟩ := p
    have ⟨hp, hi⟩ : Equiv.Corr.atomD5 gl p = true ∧ ∀ te ∈ idxs, Equiv.Corr.atomD5 gl te.2 = true := by
      simp only [Equiv.Corr.opOkD5, Equiv.Corr.opOkD, Bool.or_eq_true, List.all_eq_true,
        Bool.and_eq_true, Bool.false_eq_true, false_or] at hF
      exact ⟨hF.1.1.1.2, fun te h => (hF.1.2 te h).2⟩
    rw [Equiv.Sim.InstrF3.denote_exp'_gep]
    exact KeepS.bind (A _ _ hp) fun _ =>
      KeepS.bind (KeepS.mapM idxs fun te h => A _ _ (hi te h)) fun _ => KeepS.eou ctx _
  | _ => simp [Equiv.Corr.opOkD5, Equiv.Corr.opOkD] at hF

open Equiv.Whole.RelF3 in
/-- **The aids half of `opLeaves5`** (`RelF4.opAids4` at `opOkD5 false`): every aid of an F5 pure
operation's result is an aid of an operand local that the operation mentions, or of a `@g`'s genv
pointer. The floating-point operations' results have no aid. -/
theorem opAids5 (ctx : CallE ~> CFGtop) (q : mcfg dtyp) (x : VPos) (hgp : GlobPtrs q x)
    (op : exp dtyp) (s1 : FusedS) (v : dvalue)
    (hF : Equiv.Corr.opOkD5 false (Equiv.Corr.globNamesD q) op = true)
    (hev : TauTo (VRun ctx (denote_exp' none op) x.st) (Ret (s1, v))) :
    ∀ aid ∈ dvAids v, AidOrig q x (fun y => Equiv.Corr.mentionsD y op) aid := by
  have D := fun e (h : Equiv.Corr.atomD e = true) => atomD5_of_atomD (gl := Equiv.Corr.globNamesD q) h
  have A := fun dt e h s1 v hev => atomAids5 ctx q x hgp dt e h s1 v hev
  have K := fun dt e h => KeepS.atom5 ctx (Equiv.Corr.globNamesD q) dt e h
  intro aid ha
  cases op with
  | OP_IBinop iop t a b =>
    have ⟨ha', hb⟩ : Equiv.Corr.atomD5 (Equiv.Corr.globNamesD q) a = true ∧
        Equiv.Corr.atomD5 (Equiv.Corr.globNamesD q) b = true := by
      simp only [Equiv.Corr.opOkD5, Equiv.Corr.opOkD, Bool.or_eq_true, Bool.and_eq_true] at hF
      rcases hF with ⟨⟨_, ha⟩, hb⟩ | ⟨⟨_, ha⟩, hb⟩
      · exact ⟨D _ ha, D _ hb⟩
      · exact ⟨ha, hb⟩
    rw [denote_exp'_ibinop] at hev
    obtain ⟨s2, a1, h1, h2⟩ := vrun_bind_ret hev
    have e1 := K _ _ ha' _ _ _ h1; subst e1
    obtain ⟨s3, b1, h3, h4⟩ := vrun_bind_ret h2
    have e2 := K _ _ hb _ _ _ h3; subst e2
    obtain ⟨hr, -⟩ := vrun_eou_ret h4
    rw [eval_iop_np _ _ _ _ _ hr] at ha; cases ha
  | OP_ICmp ss c t a b =>
    have ⟨ha', hb⟩ : Equiv.Corr.atomD5 (Equiv.Corr.globNamesD q) a = true ∧
        Equiv.Corr.atomD5 (Equiv.Corr.globNamesD q) b = true := by
      simp only [Equiv.Corr.opOkD5, Equiv.Corr.opOkD, Bool.or_eq_true, Bool.and_eq_true] at hF
      rcases hF with ⟨⟨_, ha⟩, hb⟩ | ⟨⟨_, ha⟩, hb⟩
      · exact ⟨D _ ha, D _ hb⟩
      · exact ⟨ha, hb⟩
    rw [denote_exp'_icmp] at hev
    obtain ⟨s2, a1, h1, h2⟩ := vrun_bind_ret hev
    have e1 := K _ _ ha' _ _ _ h1; subst e1
    obtain ⟨s3, b1, h3, h4⟩ := vrun_bind_ret h2
    have e2 := K _ _ hb _ _ _ h3; subst e2
    obtain ⟨hr, -⟩ := vrun_eou_ret h4
    rw [eval_icmp_np _ _ _ _ _ _ hr] at ha; cases ha
  | OP_Conversion cv t a t' =>
    have ha' := conv_atom5 hF
    cases cv with
    | CONV_Pure c =>
      rw [denote_exp'_conv] at hev
      obtain ⟨s2, a1, h1, h2⟩ := vrun_bind_ret hev
      have e1 := K _ _ ha' _ _ _ h1; subst e1
      obtain ⟨hr, -⟩ := vrun_eou_ret h2
      rw [convert_pure_np _ _ _ _ _ hr] at ha; cases ha
    | CONV_Bitcast =>
      rw [Equiv.Sim.VInstrFloat.denote_exp'_bitcast] at hev
      obtain ⟨s2, a1, h1, h2⟩ := vrun_bind_ret hev
      have e1 := K _ _ ha' _ _ _ h1; subst e1
      obtain ⟨hr, -⟩ := vrun_eou_ret h2
      rw [bitcastV_np hF hr] at ha; cases ha
    | CONV_Impure c => simp [Equiv.Corr.opOkD5, Equiv.Corr.opOkD] at hF
  | OP_FBinop fop fm t a b =>
    have ⟨ha', hb⟩ := fbinop_atoms5 hF
    rw [Equiv.Sim.VInstrFloat.denote_exp'_fbinop] at hev
    obtain ⟨s2, a1, h1, h2⟩ := vrun_bind_ret hev
    have e1 := K _ _ ha' _ _ _ h1; subst e1
    obtain ⟨s3, b1, h3, h4⟩ := vrun_bind_ret h2
    have e2 := K _ _ hb _ _ _ h3; subst e2
    obtain ⟨hr, -⟩ := vrun_eou_ret h4
    rw [eval_fop_np _ _ _ _ _ hr] at ha; cases ha
  | OP_Fneg fm ta =>
    obtain ⟨t, a⟩ := ta
    have ha' := fneg_atom5 hF
    rw [Equiv.Sim.VInstrFloat.denote_exp'_fneg] at hev
    obtain ⟨s2, a1, h1, h2⟩ := vrun_bind_ret hev
    have e1 := K _ _ ha' _ _ _ h1; subst e1
    obtain ⟨hr, -⟩ := vrun_eou_ret h2
    rw [eval_fneg_np _ _ _ hr] at ha; cases ha
  | OP_FCmp c fm t a b =>
    have ⟨ha', hb⟩ := fcmp_atoms5 hF
    rw [Equiv.Sim.VInstrFloat.denote_exp'_fcmp] at hev
    obtain ⟨s2, a1, h1, h2⟩ := vrun_bind_ret hev
    have e1 := K _ _ ha' _ _ _ h1; subst e1
    obtain ⟨s3, b1, h3, h4⟩ := vrun_bind_ret h2
    have e2 := K _ _ hb _ _ _ h3; subst e2
    obtain ⟨hr, -⟩ := vrun_eou_ret h4
    rw [eval_fcmp_np _ _ _ _ _ hr] at ha; cases ha
  | OP_Select fm c y z =>
    obtain ⟨tc, c⟩ := c; obtain ⟨ty, y⟩ := y; obtain ⟨tz, z⟩ := z
    have ⟨hc, hy, hz⟩ : Equiv.Corr.atomD5 (Equiv.Corr.globNamesD q) c = true ∧
        Equiv.Corr.atomD5 (Equiv.Corr.globNamesD q) y = true ∧
        Equiv.Corr.atomD5 (Equiv.Corr.globNamesD q) z = true := by
      simp only [Equiv.Corr.opOkD5, Equiv.Corr.opOkD, Equiv.Corr.intAtomD, Equiv.Corr.tatomD5,
        Bool.or_eq_true, Bool.and_eq_true] at hF
      rcases hF with ⟨⟨⟨⟨_, _⟩, hc⟩, _, hx⟩, _, hy⟩ | ⟨⟨⟨⟨_, _⟩, hc⟩, _, hx⟩, _, hy⟩
      · exact ⟨D _ hc, D _ hx, D _ hy⟩
      · exact ⟨hc, hx, hy⟩
    rw [denote_exp'_select] at hev
    obtain ⟨s2, c1, h1, h2⟩ := vrun_bind_ret hev
    have e1 := K _ _ hc _ _ _ h1; subst e1
    obtain ⟨s3, y1, h3, h4⟩ := vrun_bind_ret h2
    have e2 := K _ _ hy _ _ _ h3; subst e2
    obtain ⟨s4, z1, h5, h6⟩ := vrun_bind_ret h4
    have e3 := K _ _ hz _ _ _ h5; subst e3
    obtain ⟨hr, -⟩ := vrun_eou_ret h6
    rcases select_aids hr aid ha with h | h
    · exact (A _ _ hy _ _ h3 aid h).mono fun w hw => by simp [Equiv.Corr.mentionsD, hw]
    · exact (A _ _ hz _ _ h5 aid h).mono fun w hw => by simp [Equiv.Corr.mentionsD, hw]
  | OP_ExtractValue y idxs =>
    obtain ⟨ty, y⟩ := y
    have hy : Equiv.Corr.atomD5 (Equiv.Corr.globNamesD q) y = true := by
      simp only [Equiv.Corr.opOkD5, Equiv.Corr.opOkD, Equiv.Corr.tatomD5, Bool.or_eq_true,
        Bool.and_eq_true, Bool.false_eq_true, false_or] at hF
      exact hF.2
    rw [denote_exp'_extractvalue] at hev
    obtain ⟨s2, y1, h1, h2⟩ := vrun_bind_ret hev
    have e1 := K _ _ hy _ _ _ h1; subst e1
    obtain ⟨hr, -⟩ := vrun_eou_ret h2
    exact (A _ _ hy _ _ h1 aid (extractvalue_aids hr aid ha)).mono fun w hw => by
      simp [Equiv.Corr.mentionsD, hw]
  | OP_InsertValue y e idxs =>
    obtain ⟨ty, y⟩ := y; obtain ⟨te, e⟩ := e
    have ⟨hy, he⟩ : Equiv.Corr.atomD5 (Equiv.Corr.globNamesD q) y = true ∧
        Equiv.Corr.atomD5 (Equiv.Corr.globNamesD q) e = true := by
      simp only [Equiv.Corr.opOkD5, Equiv.Corr.opOkD, Equiv.Corr.tatomD5, Bool.or_eq_true,
        Bool.and_eq_true, Bool.false_eq_true, false_or] at hF
      exact ⟨hF.1.2, hF.2.2⟩
    rw [denote_exp'_insertvalue] at hev
    obtain ⟨s2, y1, h1, h2⟩ := vrun_bind_ret hev
    have e1 := K _ _ hy _ _ _ h1; subst e1
    obtain ⟨s3, e1, h3, h4⟩ := vrun_bind_ret h2
    have e2 := K _ _ he _ _ _ h3; subst e2
    obtain ⟨hr, -⟩ := vrun_eou_ret h4
    rcases insertvalue_aids hr aid ha with h | h
    · exact (A _ _ hy _ _ h1 aid h).mono fun w hw => by simp [Equiv.Corr.mentionsD, hw]
    · exact (A _ _ he _ _ h3 aid h).mono fun w hw => by simp [Equiv.Corr.mentionsD, hw]
  | OP_ExtractElement y i =>
    obtain ⟨ty, y⟩ := y; obtain ⟨ti, i⟩ := i
    have ⟨hy, hi⟩ : Equiv.Corr.atomD5 (Equiv.Corr.globNamesD q) y = true ∧
        Equiv.Corr.atomD5 (Equiv.Corr.globNamesD q) i = true := by
      simp only [Equiv.Corr.opOkD5, Equiv.Corr.opOkD, Equiv.Corr.tatomD5, Bool.or_eq_true,
        Bool.and_eq_true, Bool.false_eq_true, false_or] at hF
      exact ⟨hF.1.1.2.2, hF.2⟩
    rw [denote_exp'_extractelement] at hev
    obtain ⟨s2, y1, h1, h2⟩ := vrun_bind_ret hev
    have e1 := K _ _ hy _ _ _ h1; subst e1
    obtain ⟨s3, i1, h3, h4⟩ := vrun_bind_ret h2
    have e2 := K _ _ hi _ _ _ h3; subst e2
    obtain ⟨hr, -⟩ := vrun_eou_ret h4
    exact (A _ _ hy _ _ h1 aid (extractelement_aids hr aid ha)).mono fun w hw => by
      simp [Equiv.Corr.mentionsD, hw]
  | OP_InsertElement y e i =>
    obtain ⟨ty, y⟩ := y; obtain ⟨te, e⟩ := e; obtain ⟨ti, i⟩ := i
    have ⟨hy, he, hi⟩ : Equiv.Corr.atomD5 (Equiv.Corr.globNamesD q) y = true ∧
        Equiv.Corr.atomD5 (Equiv.Corr.globNamesD q) e = true ∧
        Equiv.Corr.atomD5 (Equiv.Corr.globNamesD q) i = true := by
      simp only [Equiv.Corr.opOkD5, Equiv.Corr.opOkD, Equiv.Corr.tatomD5, Bool.or_eq_true,
        Bool.and_eq_true, Bool.false_eq_true, false_or] at hF
      exact ⟨hF.1.1.1.2.2, hF.1.1.2.2, hF.2⟩
    rw [denote_exp'_insertelement] at hev
    obtain ⟨s2, y1, h1, h2⟩ := vrun_bind_ret hev
    have e1 := K _ _ hy _ _ _ h1; subst e1
    obtain ⟨s3, e1, h3, h4⟩ := vrun_bind_ret h2
    have e2 := K _ _ he _ _ _ h3; subst e2
    obtain ⟨s4, eb, h5, h6⟩ := vrun_bind_ret h4
    obtain ⟨hb, rfl⟩ := vrun_eou_ret h5
    obtain ⟨s5, i1, h7, h8⟩ := vrun_bind_ret h6
    have e4 := K _ _ hi _ _ _ h7; subst e4
    obtain ⟨hr, -⟩ := vrun_eou_ret h8
    have hbe : DVALUE_Base eb = e1 := by
      unfold dvalue_to_dvalue_base at hb; split at hb <;> cases hb; rfl
    rcases insertelement_aids hr aid ha with h | h
    · exact (A _ _ hy _ _ h1 aid h).mono fun w hw => by simp [Equiv.Corr.mentionsD, hw]
    · rw [hbe] at h
      exact (A _ _ he _ _ h3 aid h).mono fun w hw => by simp [Equiv.Corr.mentionsD, hw]
  | OP_ShuffleVector y z mk =>
    obtain ⟨ty, y⟩ := y; obtain ⟨tz, z⟩ := z; obtain ⟨tm, mk⟩ := mk
    have ⟨hy, hz, hm⟩ : Equiv.Corr.atomD5 (Equiv.Corr.globNamesD q) y = true ∧
        Equiv.Corr.atomD5 (Equiv.Corr.globNamesD q) z = true ∧
        Equiv.Corr.atomD5 (Equiv.Corr.globNamesD q) mk = true := by
      simp only [Equiv.Corr.opOkD5, Equiv.Corr.opOkD, Equiv.Corr.tatomD5, Bool.or_eq_true,
        Bool.and_eq_true, Bool.false_eq_true, false_or] at hF
      exact ⟨hF.1.1.1.2.2, hF.1.1.2.2, hF.2⟩
    rw [denote_exp'_shuffle] at hev
    obtain ⟨s2, y1, h1, h2⟩ := vrun_bind_ret hev
    have e1 := K _ _ hy _ _ _ h1; subst e1
    obtain ⟨s3, z1, h3, h4⟩ := vrun_bind_ret h2
    have e2 := K _ _ hz _ _ _ h3; subst e2
    obtain ⟨s4, m1, h5, h6⟩ := vrun_bind_ret h4
    have e3 := K _ _ hm _ _ _ h5; subst e3
    obtain ⟨hr, -⟩ := vrun_eou_ret h6
    rcases shuffle_aids hr aid ha with h | h
    · exact (A _ _ hy _ _ h1 aid h).mono fun w hw => by simp [Equiv.Corr.mentionsD, hw]
    · exact (A _ _ hz _ _ h3 aid h).mono fun w hw => by simp [Equiv.Corr.mentionsD, hw]
  | OP_GetElementPtr fl t p idxs =>
    obtain ⟨tp, p⟩ := p
    have ⟨hp, hi⟩ : Equiv.Corr.atomD5 (Equiv.Corr.globNamesD q) p = true ∧
        ∀ te ∈ idxs, Equiv.Corr.atomD5 (Equiv.Corr.globNamesD q) te.2 = true := by
      simp only [Equiv.Corr.opOkD5, Equiv.Corr.opOkD, Bool.or_eq_true, List.all_eq_true,
        Bool.and_eq_true, Bool.false_eq_true, false_or] at hF
      exact ⟨hF.1.1.1.2, fun te h => (hF.1.2 te h).2⟩
    rw [Equiv.Sim.InstrF3.denote_exp'_gep] at hev
    obtain ⟨s2, p1, h1, h2⟩ := vrun_bind_ret hev
    have e1 := K _ _ hp _ _ _ h1; subst e1
    obtain ⟨s3, vs, h3, h4⟩ := vrun_bind_ret h2
    have e2 := KeepS.mapM (ctx := ctx) idxs (fun te h => K _ _ (hi te h)) _ _ _ h3; subst e2
    obtain ⟨hr, -⟩ := vrun_eou_ret h4
    exact (A _ _ hp _ _ h1 aid (gep_aids hr aid ha)).mono fun w hw => by
      simp [Equiv.Corr.mentionsD, hw]
  | _ => simp [Equiv.Corr.opOkD5, Equiv.Corr.opOkD] at hF

end Ops5

/-- **`opLeaves5`** (`RelF4.opLeaves4` at `opOkD5 false`; otherwise word for word): an F5 pure
operation keeps Vellvm's state (`opState5`), and every aid of its result is an aid of an operand
local (not `ex`, by `hxa`) or of a `@g`'s genv pointer (`globalLogE`) (`opAids5`). -/
theorem opLeaves5 {q : mcfg dtyp} (F : Equiv.Whole.RunHypF3.FTab) (x : VPos) (ex : Option local_id)
    (op : exp dtyp) (s1 : FusedS) (v : dvalue) (hgp : GlobPtrs q x)
    (hF : Equiv.Corr.opOkD5 false (Equiv.Corr.globNamesD q) op = true)
    (hev : Equiv.Sim.VInstr.TauTo (VRun (mcfg_ctx F) (denote_exp' none op) x.st) (Ret (s1, v)))
    (hxa : ∀ y, ex = some y → Equiv.Corr.mentionsD y op = false) :
    s1 = x.st ∧ ∀ aid ∈ RelF3.dvAids v,
      (∃ y u, Maps.lookup y (locals x.st) = some u ∧ ex ≠ some y ∧ aid ∈ RelF3.dvAids u) ∨
      (GlueF4.globalLogE q x aid).isSome = true := by
  refine ⟨opState5 (mcfg_ctx F) _ op x.st s1 v hF hev, fun aid ha => ?_⟩
  rcases opAids5 (mcfg_ctx F) q x hgp op s1 v hF hev aid ha with ⟨y, u, hl, hm, hu⟩ | h
  · refine .inl ⟨y, u, hl, fun he => ?_, hu⟩
    simp only [hxa y he] at hm; cases hm
  · exact .inr h

/-! ## `load` and `store` at F5's memory types -/

section LoadStore5
open Vellvm.Semantics.MemoryBytes Vellvm.Semantics.EOU Equiv.Whole.RelF3

/-- **A returning `load` keeps Vellvm's state**, and at a `memTyD5` type its value has no pointer
(`RelF4.load_keeps` at `memTyD5`). -/
theorem load_keeps5 (dt : dtyp) (a : dvalue) (σ σ' : Equiv.Bridge.VState) (v : dvalue)
    (h : Equiv.Ops.runMemE (handle_memoryM (Load dt a)) σ = .raise_ret (σ', v)) :
    σ' = σ ∧ (Equiv.Corr.memTyD5 dt = true → dvPtrs v = []) := by
  simp only [handle_memoryM] at h
  split at h
  · rename_i p
    simp only [read_dvalue, Equiv.Sim.memS_bind_eq, Equiv.Ops.runMemE_bind, Equiv.Ops.runMemE_lift] at h
    obtain ⟨⟨σ1, bs⟩, hb, h⟩ := eou_bind_ret h
    have h1 : σ1 = σ := (KeepsSame.bind (KeepsSame.lift _)
      (fun _ => KeepsSame.mapAcc (fun q => keepsSame_read_byte q) _ _)) σ σ1 bs hb
    cases hm : memory_bytes_to_dvalue bs dt with
    | raise_ret w =>
      rw [hm] at h; cases h
      exact ⟨h1, fun hd => dvPtrs_mbtd5 bs dt hd v hm⟩
    | _ => rw [hm] at h; cases h
  · cases h

open Equiv.Whole.RunHypF3 in
/-- **A returning `store`** (`RelF4.store_run_inv` with the value atom at `atomVal5`; the address
atom stays at `atomVal4`): Vellvm's handler returned at `σ'`, and the step kept the locals. -/
theorem store_run_inv5 (F : FTab) (n : int_ast) (t pt : dtyp) (v p : exp dtyp)
    (anns : List (annotation dtyp)) (md : List (metadata dtyp)) (va : Option _) (s s' : FusedS)
    (w a : dvalue) (hpt : Equiv.Corr.ptrD pt = true)
    (hv : Equiv.Sim.OpdF5.atomVal5 (locals s) (globals s) (some t) v = some w)
    (ha : Equiv.Sim.LocalsLive4.atomVal4 (locals s) (globals s) (some pt) p = some a)
    (hrun : RunsTo F (denote_instr ((IVoid n, INSTR_Store (t, v) (pt, p) anns), md) va) s () s') :
    ∃ σ', Equiv.Ops.runMemE (handle_memoryM (Store t a w)) s.1 = .raise_ret (σ', ()) ∧
      s' = (σ', s.2) := by
  have hpt' : pt = .DTYPE_Base .DTYPE_Pointer := by
    cases pt <;> simp [Equiv.Corr.ptrD] at hpt
    rename_i b; cases b <;> simp at hpt ⊢
  subst hpt'
  have h0 := hrun (VRunner (mcfg_ctx F) Unit) rfl (fun _ => Ret ())
  rw [Equiv.Sim.InstrF3.denote_instr_store n t v p anns md va, bind_bind] at h0
  have h1 := TauTo.ret_of (Equiv.Sim.OpdF5.VRun_atom5 (VRunner (mcfg_ctx F) Unit) _ v _ s w hv)
    (by simpa only [VRunner, VRun_ret] using h0)
  rw [bind_bind] at h1
  have h2 := TauTo.ret_of (Equiv.Sim.InstrF4Mem.VRun_atom4 (VRunner (mcfg_ctx F) Unit) _ p _ s a ha) h1
  rcases Equiv.Sim.InstrF3.assert_alignment_cases a anns (Equiv.Sim.InstrF3.storeAlignMsg md) with hal | hal <;>
    rw [hal, bind_bind] at h2
  · rw [VRun_EOU_ret] at h2
    simp only [VRunner] at h2
    by_cases hnp : a = DVALUE_Base DVALUE_Poison
    · subst hnp
      simp only [Equiv.Sim.InstrF3.storeV] at h2
      have e : ∀ {Y Z : Type} (k : Y → CFGtop Z),
          ITree.bind (raiseUB (Equiv.Sim.InstrF3.storePoisonMsg md) : CFGtop Y) k =
            raiseUB (Equiv.Sim.InstrF3.storePoisonMsg md) := fun k => bind_void _ k
      rw [e, e, VRun_raiseUB] at h2
      simp only [raiseUB, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis] at h2
      exact (TauTo.not_vis_ret h2).elim
    rw [bind_bind, Equiv.Sim.InstrF3.storeV_ne md t a w hnp, Equiv.Sim.InstrF3.store_eq, bind_vis,
      VRun_mem_bind, Equiv.Ops.memM_interp_eq_runMemE] at h2
    generalize hR : Equiv.Ops.runMemE (handle_memoryM (Store t a w)) s.1 = R at h2
    cases R with
    | raise_ret r =>
      obtain ⟨σ', u⟩ := r
      cases u
      simp only [EOU_to_itree, ITree.pure_eq, bind_ret_l, VRun_ret] at h2
      have := TauTo.ret_ret (TauTo.tau_inv (TauTo.tau_inv (TauTo.tau_inv h2)))
      cases this
      exact ⟨σ', rfl, rfl⟩
    | _ =>
      simp only [EOU_to_itree, raise, raiseUB, raiseOOM, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis, bind_bind] at h2
      exact (TauTo.not_vis_ret h2).elim
  · rw [VRun_EOU_ub] at h2
    simp only [raiseUB, Vellvm.Utils.ITreeUtil.trigger_cast', ITree.trigger, bind_vis] at h2
    exact (TauTo.not_vis_ret h2).elim

end LoadStore5

/-! ## The four per-instruction cases -/

/-- **`localsInLogG_leaf5` for an F5 pure operation** (`RelF4.localsInLogG_leaf4_op` at
`hF : instrOkD5 false …`; otherwise word for word). -/
theorem localsInLogG_leaf5_op {q : mcfg dtyp} {μ : MemMap} {mem : Mem}
    (F : Equiv.Whole.RunHypF3.FTab) (x : VPos)
    (i : Equiv.Whole.RunHypF3.VInstrT) (st' : FusedS)
    (log' : N → Option Equiv.Whole.RunHypF3.LogE) (ex : Option local_id) {hasA : Bool}
    (id : raw_id) (op : exp dtyp) (hi : i.1 = (IId id, INSTR_Op op))
    (hF : Equiv.Corr.instrOkD5 false (Equiv.Corr.defNamesD q ++ Equiv.Corr.declNamesD q)
      (Equiv.Corr.declNamesD q) (Equiv.Corr.globNamesD q) hasA i.1 = true)
    (hrun : Equiv.Whole.RunHypF3.RunsTo F (denote_instr i x.top.va) x.st () st')
    (hlog : Equiv.Whole.RunHypF3.logAfter F i x.st st' x.log log')
    (hMF : Equiv.Ops.MemF3 μ x.st.1 mem)
    (hLG : LocalsInLogG q x ex) (hMLG : GlueF4.MemInLogG q x)
    (hxa : ∀ y, ex = some y → Equiv.Corr.instrMentionsD y i.1.2 = false)
    (hgp : GlobPtrs q x) :
    LeafConcl4 q x ex st' log' := by
  rcases Equiv.Whole.RunHypF3.logAfter_cases F i x.top.va x.st st' x.log log' hrun hlog with
    ⟨-, rfl⟩ | ⟨y, t, anns, n, base, aidN, -, hy, -⟩
  case inr => rw [hi] at hy; simp at hy
  obtain ⟨⟨iid, ins⟩, md⟩ := i
  simp only [Prod.mk.injEq] at hi; obtain ⟨rfl, rfl⟩ := hi
  have h0 := hrun (VRunner (mcfg_ctx F) Unit) rfl (fun _ => Ret ())
  simp only [VRunner, VRun_ret] at h0
  rw [denote_instr_op, bind_bind, VRun_bind] at h0
  obtain ⟨⟨s1, v⟩, hev, hk⟩ := tauTo_bind_ret_inv4 h0
  simp only [lwrite_eq, bind_vis, bind_ret_l, VRun_write, VRun_ret] at hk
  have hst := Equiv.Whole.RunHypF3.TauTo.ret_ret (Equiv.Whole.RunHypF3.TauTo.tau_inv (Equiv.Whole.RunHypF3.TauTo.tau_inv (Equiv.Whole.RunHypF3.TauTo.tau_inv hk)))
  simp only [Prod.mk.injEq, and_true] at hst
  subst hst
  obtain ⟨rfl, hv⟩ := opLeaves5 (q := q) F x ex op s1 v hgp hF hev hxa
  refine ⟨fun j w hw hj aid ha => ?_, fun _ _ _ hr => .inl hr⟩
  simp only [locals_withLocals] at hw
  by_cases hji : id = j
  · subst hji
    rw [Equiv.Sim.RMLaw.lookup_add_eq] at hw; cases hw
    rcases hv aid ha with h | h
    · exact .inl h
    · exact .inr (.inl h)
  · rw [Equiv.Sim.RMLaw.lookup_add_ne _ _ hji] at hw
    exact .inl ⟨j, w, hw, hj, ha⟩

/-- **`localsInLogG_leaf5` for an `alloca`** (`RelF4.localsInLogG_leaf4_alloca` at
`hF : instrOkD5 false …`, so at a `memTyD5` type; otherwise word for word). -/
theorem localsInLogG_leaf5_alloca {q : mcfg dtyp} {μ : MemMap} {mem : Mem}
    (F : Equiv.Whole.RunHypF3.FTab) (x : VPos)
    (i : Equiv.Whole.RunHypF3.VInstrT) (st' : FusedS)
    (log' : N → Option Equiv.Whole.RunHypF3.LogE) (ex : Option local_id) {hasA : Bool}
    (id : raw_id) (t : dtyp) (anns : List (annotation dtyp)) (hi : i.1 = (IId id, INSTR_Alloca t anns))
    (hF : Equiv.Corr.instrOkD5 false (Equiv.Corr.defNamesD q ++ Equiv.Corr.declNamesD q)
      (Equiv.Corr.declNamesD q) (Equiv.Corr.globNamesD q) hasA i.1 = true)
    (hrun : Equiv.Whole.RunHypF3.RunsTo F (denote_instr i x.top.va) x.st () st')
    (hlog : Equiv.Whole.RunHypF3.logAfter F i x.st st' x.log log')
    (hMF : Equiv.Ops.MemF3 μ x.st.1 mem)
    (hLG : LocalsInLogG q x ex) (hMLG : GlueF4.MemInLogG q x)
    (hxa : ∀ y, ex = some y → Equiv.Corr.instrMentionsD y i.1.2 = false) :
    LeafConcl4 q x ex st' log' := by
  have hcases := Equiv.Whole.RunHypF3.logAfter_cases F i x.top.va x.st st' x.log log' hrun hlog
  obtain ⟨⟨iid, ins⟩, md⟩ := i
  simp only [Prod.mk.injEq] at hi
  obtain ⟨rfl, rfl⟩ := hi
  have hok : Equiv.Corr.memTyD5 t = true ∧ anns.all Equiv.Corr.allocaAnnD = true := by
    simpa only [Equiv.Corr.instrOkD5, Bool.and_eq_true] using hF
  have hne := Equiv.Corr.numElems_none hok.2
  have hv := Equiv.Sim.MemF5Helpers.dtyp_eqb_void_of_memTyD5 hok.1
  obtain ⟨σ', v, hR, rfl⟩ := alloca_run_inv F id t anns md x.top.va x.st st' hne hv hrun
  rw [Equiv.Ops.AllocaAux.alloca_run t 1 _ x.st.1 hv] at hR
  cases hR
  rcases hcases with ⟨hn, -⟩ | ⟨y, t', anns', n, base, aidN, hN, hi', -, -, hl'⟩
  · exact absurd rfl (hn id t anns)
  refine ⟨fun j w hw hj aid haid => ?_, fun a mb aid0 hr => ?_⟩
  · by_cases hji : id = j
    · subst hji
      rw [locals_withLocals, Equiv.Sim.RMLaw.lookup_add_eq] at hw; cases hw
      simp only [RelF3.dvAids, Equiv.Bridge.VPtr.aid?, Option.toList, List.mem_singleton] at haid
      subst haid
      right; right; rw [hl', hN]; simp
    · rw [locals_withLocals, Equiv.Sim.RMLaw.lookup_add_ne _ _ hji] at hw
      exact .inl ⟨j, w, hw, hj, haid⟩
  · by_cases hin : ∃ j : Nat, j < (Vellvm.Utils.ListUtil.concat_acc
        (Vellvm.Utils.ListUtil.repeatN 1 (generate_poison_bytes t))).length ∧
        a = Z.ofInt ((Vellvm.Semantics.Handlers.Memory.next_key_with_alignment
          x.st.1.state_memory_stack.Memory_stack_memory
          (match Vellvm.Semantics.Attributes.explicit_alignment anns with
            | none => (Vellvm.Semantics.Interfaces.Sizeof.dtyp_alignment t).preferred_alignment
            | some a => a)).toInt + j)
    · obtain ⟨j, hj, rfl⟩ := hin
      simp only [withLocals] at hr
      erw [Equiv.Bridge.read_allocStack_in _ _ _ _ j hj] at hr; cases hr
      refine .inr fun aid haid => ?_
      rw [mbAids_of_mem_poison (List.getElem_mem hj)] at haid; cases haid
    · refine .inl ?_
      simp only [withLocals] at hr
      erw [Equiv.Bridge.read_allocStack_out _ _ _ _ a
        (fun j hj he => hin ⟨j, hj, he⟩)] at hr
      exact hr

/-- **`localsInLogG_leaf5` for a `load`** (`RelF4.localsInLogG_leaf4_load` at
`hF : instrOkD5 false …`, so at a `memTyD5` type; otherwise word for word, the address at
`atomVal4`). -/
theorem localsInLogG_leaf5_load {q : mcfg dtyp}
    (F : Equiv.Whole.RunHypF3.FTab) (x : VPos)
    (i : Equiv.Whole.RunHypF3.VInstrT) (st' : FusedS)
    (log' : N → Option Equiv.Whole.RunHypF3.LogE) (ex : Option local_id) {hasA : Bool}
    (id : raw_id) (t : dtyp) (pt : dtyp) (p : exp dtyp) (anns : List (annotation dtyp)) (hi : i.1 = (IId id, INSTR_Load t (pt, p) anns))
    (hF : Equiv.Corr.instrOkD5 false (Equiv.Corr.defNamesD q ++ Equiv.Corr.declNamesD q)
      (Equiv.Corr.declNamesD q) (Equiv.Corr.globNamesD q) hasA i.1 = true)
    (hrun : Equiv.Whole.RunHypF3.RunsTo F (denote_instr i x.top.va) x.st () st')
    (hlog : Equiv.Whole.RunHypF3.logAfter F i x.st st' x.log log')
    (hld : Equiv.Corr.loadMdNone i.2 = true ∧
      ∃ a, Equiv.Sim.LocalsLive4.atomVal4 (locals x.st) (globals x.st) (some pt) p = some a) :
    LeafConcl4 q x ex st' log' := by
  obtain ⟨⟨iid, ins⟩, md⟩ := i
  simp only [Prod.mk.injEq] at hi
  obtain ⟨rfl, rfl⟩ := hi
  obtain ⟨hmd, a, ha⟩ := hld
  obtain ⟨σ', v, hR, rfl⟩ := load_run_inv F id t pt p anns md x.top.va x.st st' a hmd ha hrun
  obtain ⟨rfl, hv⟩ := load_keeps5 t a _ _ v hR
  have hl : log' = x.log := hlog
  subst hl
  have hd : Equiv.Corr.memTyD5 t = true := by
    simp only [Equiv.Corr.instrOkD5, Bool.and_eq_true] at hF; exact hF.1.1.1
  refine ⟨fun j w hw hj aid haid => ?_, fun _ _ _ hr => .inl hr⟩
  by_cases hji : id = j
  · subst hji
    rw [locals_withLocals, Equiv.Sim.RMLaw.lookup_add_eq] at hw; cases hw
    rw [RelF3.dvAids_nil_of_dvPtrs (by simp [hv hd])] at haid; cases haid
  · rw [locals_withLocals, Equiv.Sim.RMLaw.lookup_add_ne _ _ hji] at hw
    exact .inl ⟨j, w, hw, hj, haid⟩

/-- **`localsInLogG_leaf5` for a `store`** (`RelF4.localsInLogG_leaf4_store` at
`hF : instrOkD5 false …`, with the stored value at `atomVal5`; the address stays at `atomVal4`). -/
theorem localsInLogG_leaf5_store {q : mcfg dtyp}
    (F : Equiv.Whole.RunHypF3.FTab) (x : VPos)
    (i : Equiv.Whole.RunHypF3.VInstrT) (st' : FusedS)
    (log' : N → Option Equiv.Whole.RunHypF3.LogE) (ex : Option local_id) {hasA : Bool}
    (n : int_ast) (t : dtyp) (v : exp dtyp) (pt : dtyp) (p : exp dtyp) (anns : List (annotation dtyp)) (hi : i.1 = (IVoid n, INSTR_Store (t, v) (pt, p) anns))
    (hF : Equiv.Corr.instrOkD5 false (Equiv.Corr.defNamesD q ++ Equiv.Corr.declNamesD q)
      (Equiv.Corr.declNamesD q) (Equiv.Corr.globNamesD q) hasA i.1 = true)
    (hrun : Equiv.Whole.RunHypF3.RunsTo F (denote_instr i x.top.va) x.st () st')
    (hlog : Equiv.Whole.RunHypF3.logAfter F i x.st st' x.log log')
    (hsv : ∃ w a, Equiv.Sim.OpdF5.atomVal5 (locals x.st) (globals x.st) (some t) v = some w ∧
      Equiv.Sim.LocalsLive4.atomVal4 (locals x.st) (globals x.st) (some pt) p = some a ∧
      ∀ bs, Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes t w none = .raise_ret bs →
        ∀ mb ∈ bs, GlueF4.mbAids mb = []) :
    LeafConcl4 q x ex st' log' := by
  obtain ⟨⟨iid, ins⟩, md⟩ := i
  simp only [Prod.mk.injEq] at hi
  obtain ⟨rfl, rfl⟩ := hi
  obtain ⟨w, a, hv, ha, hser⟩ := hsv
  have hpt : Equiv.Corr.ptrD pt = true := by
    simp only [Equiv.Corr.instrOkD5, Bool.and_eq_true] at hF; exact hF.1.1.2
  obtain ⟨σ', hR, rfl⟩ := store_run_inv5 F n t pt v p anns md x.top.va x.st st' w a hpt hv ha hrun
  have hl : log' = x.log := hlog
  subst hl
  obtain ⟨bs, hbs, hkept⟩ := store_kept x.st.1 t a w hR
  refine leafConcl4_of_locals q x ex _ _ rfl fun z mb aid0 hr => ?_
  rcases hkept z _ hr with h | h
  · exact .inl h
  · exact .inr fun aid haid => by rw [hser bs hbs mb h] at haid; cases haid

/-! ## The leaf -/

open Equiv.Whole.RelF3 in
/-- **`localsInLogG_leaf5`** (`RelF4.localsInLogG_leaf4` at F5): the per-instruction premises
`hleaf`/`hbyte` of `localsInLogG_step4` for an F5 non-call instruction. F4's statement, binders and
order, with `hF : instrOkD5 false …` and the stored value of `hsv` at `atomVal5` (module
docstring). By cases, from `localsInLogG_leaf5_op/_alloca/_load/_store` (comment: the state and log
are kept; call: excluded by `hnc`). -/
theorem localsInLogG_leaf5 {q : mcfg dtyp} {μ : MemMap} {mem : Mem}
    (F : Equiv.Whole.RunHypF3.FTab) (x : VPos)
    (i : Equiv.Whole.RunHypF3.VInstrT) (c : code dtyp) (st' : FusedS)
    (log' : N → Option Equiv.Whole.RunHypF3.LogE) (ex : Option local_id) {hasA : Bool}
    (hF : Equiv.Corr.instrOkD5 false (Equiv.Corr.defNamesD q ++ Equiv.Corr.declNamesD q)
      (Equiv.Corr.declNamesD q) (Equiv.Corr.globNamesD q) hasA i.1 = true)
    (hnc : ∀ dt fv args anns obs, i.1.2 ≠ INSTR_Call (dt, fv) args anns obs)
    (hrun : Equiv.Whole.RunHypF3.RunsTo F (denote_instr i x.top.va) x.st () st')
    (hlog : Equiv.Whole.RunHypF3.logAfter F i x.st st' x.log log')
    (hMF : Equiv.Ops.MemF3 μ x.st.1 mem)
    (hLG : LocalsInLogG q x ex) (hMLG : GlueF4.MemInLogG q x)
    (hxa : ∀ y, ex = some y → Equiv.Corr.instrMentionsD y i.1.2 = false)
    (hld : ∀ id t pt p anns, i.1 = (IId id, INSTR_Load t (pt, p) anns) →
      Equiv.Corr.loadMdNone i.2 = true ∧
      ∃ a, Equiv.Sim.LocalsLive4.atomVal4 (locals x.st) (globals x.st) (some pt) p = some a)
    (hsv : ∀ n t v pt p anns, i.1 = (IVoid n, INSTR_Store (t, v) (pt, p) anns) →
      ∃ w a, Equiv.Sim.OpdF5.atomVal5 (locals x.st) (globals x.st) (some t) v = some w ∧
        Equiv.Sim.LocalsLive4.atomVal4 (locals x.st) (globals x.st) (some pt) p = some a ∧
        ∀ bs, Vellvm.Semantics.MemoryBytes.dvalue_to_memory_bytes t w none = .raise_ret bs →
          ∀ mb ∈ bs, GlueF4.mbAids mb = [])
    (hgp : GlobPtrs q x) :
    (∀ j v, Maps.lookup j (locals st') = some v → ex ≠ some j → ∀ aid ∈ RelF3.dvAids v,
      (∃ y u, Maps.lookup y (locals x.st) = some u ∧ ex ≠ some y ∧ aid ∈ RelF3.dvAids u) ∨
      (GlueF4.globalLogE q x aid).isSome = true ∨ (log' aid).isSome = true) ∧
    (∀ a mb aid0, read_byte_raw_mem st'.1.state_memory_stack.Memory_stack_memory a =
        some (mb, some aid0) →
      read_byte_raw_mem x.st.1.state_memory_stack.Memory_stack_memory a = some (mb, some aid0) ∨
        ∀ aid ∈ GlueF4.mbAids mb,
          (∃ y u, Maps.lookup y (locals x.st) = some u ∧ ex ≠ some y ∧ aid ∈ RelF3.dvAids u) ∨
          (GlueF4.globalLogE q x aid).isSome = true ∨ (log' aid).isSome = true) := by
  show LeafConcl4 q x ex st' log'
  obtain ⟨⟨iid, ins⟩, md⟩ := i
  cases ins with
  | INSTR_Comment str =>
    cases comment_run F iid str md _ _ _ hrun
    have : log' = x.log := by cases iid <;> exact hlog
    subst this; exact leafConcl4_same q x ex
  | INSTR_Op op =>
    cases iid with
    | IId id => exact localsInLogG_leaf5_op F x _ st' log' ex id op rfl hF hrun hlog hMF hLG hMLG hxa hgp
    | IVoid _ => simp [Equiv.Corr.instrOkD5] at hF
  | INSTR_Alloca t anns =>
    cases iid with
    | IId id => exact localsInLogG_leaf5_alloca F x _ st' log' ex id t anns rfl hF hrun hlog hMF hLG hMLG hxa
    | IVoid _ => simp [Equiv.Corr.instrOkD5] at hF
  | INSTR_Load t pp anns =>
    obtain ⟨pt, p⟩ := pp
    cases iid with
    | IId id => exact localsInLogG_leaf5_load F x _ st' log' ex id t pt p anns rfl hF hrun hlog (hld id t pt p anns rfl)
    | IVoid _ => simp [Equiv.Corr.instrOkD5] at hF
  | INSTR_Store tv pp anns =>
    obtain ⟨t, v⟩ := tv; obtain ⟨pt, p⟩ := pp
    cases iid with
    | IVoid n => exact localsInLogG_leaf5_store F x _ st' log' ex n t v pt p anns rfl hF hrun hlog (hsv n t v pt p anns rfl)
    | IId _ => simp [Equiv.Corr.instrOkD5] at hF
  | INSTR_Call d a anns obs => exact absurd rfl (hnc d.1 d.2 a anns obs)
  | _ => cases iid <;> simp [Equiv.Corr.instrOkD5] at hF

/-! ## Examples (rule 6)

The new premise `hF` (`instrOkD5 false`) on `double_mem_call.ll`'s `double` instructions
(`InstrF5MemExamples.allocaD`/`storeD`/`loadD`), which F4's `instrOkD4` rejects, and an `fadd` of a
`double` literal, which F4's `opOkD4` rejects; mutations: `x86_fp80` is not F5, and `frem` is not an
F5 operation. `hsv`'s value at `atomVal5`: the `double` literal `2.0` has a value (`atomVal5_two`)
that `atomVal4` does not give. -/

section Examples
open Equiv.Sim.InstrF5MemExamples (xp xx xy dblT ptrT al8 allocaD storeD loadD two)

/-- `store double 2.0, ptr %p, align 8`: `hF` holds. -/
def storeLitD : instr_id × instr dtyp :=
  (.IVoid 0, .INSTR_Store (dblT, .EXP_Float two) (ptrT, .EXP_Ident (.ID_Local xp)) [al8])
/-- `%y = fadd double %x, 2.0`. -/
def faddD : instr_id × instr dtyp :=
  (.IId xy, .INSTR_Op (.OP_FBinop .FAdd [] dblT (.EXP_Ident (.ID_Local xx)) (.EXP_Float two)))
/-- `%y = frem double %x, 2.0` (mutation). -/
def fremD : instr_id × instr dtyp :=
  (.IId xy, .INSTR_Op (.OP_FBinop .FRem [] dblT (.EXP_Ident (.ID_Local xx)) (.EXP_Float two)))

/-- **Instance** of `hF` at each of `double_mem_call.ll`'s instructions and the two above. -/
theorem hF_alloca : Equiv.Corr.instrOkD5 false [] [] [] true allocaD = true := by decide +kernel
theorem hF_store : Equiv.Corr.instrOkD5 false [] [] [] true storeD = true := by decide +kernel
theorem hF_load : Equiv.Corr.instrOkD5 false [] [] [] true loadD = true := by decide +kernel
theorem hF_storeLit : Equiv.Corr.instrOkD5 false [] [] [] true storeLitD = true := by decide +kernel
theorem hF_fadd : Equiv.Corr.instrOkD5 false [] [] [] true faddD = true := by decide +kernel

/-- **The F4 statement does not cover them**: `instrOkD4` rejects each. -/
theorem not_hF4_alloca : Equiv.Corr.instrOkD4 false [] [] [] true allocaD = false := by decide +kernel
theorem not_hF4_load : Equiv.Corr.instrOkD4 false [] [] [] true loadD = false := by decide +kernel
theorem not_hF4_storeLit : Equiv.Corr.instrOkD4 false [] [] [] true storeLitD = false := by decide +kernel
theorem not_hF4_fadd : Equiv.Corr.instrOkD4 false [] [] [] true faddD = false := by decide +kernel

/-- **Mutations**: an `x86_fp80` `alloca` and an `frem` are not F5. -/
theorem not_hF_fp80 : Equiv.Corr.instrOkD5 false [] [] [] true
    (.IId xp, .INSTR_Alloca (.DTYPE_Base (.DTYPE_FP .FP_x86_fp80)) [al8]) = false := by decide +kernel
theorem not_hF_frem : Equiv.Corr.instrOkD5 false [] [] [] true fremD = false := by decide +kernel

/-- **`hsv`'s value at `atomVal5`**: the stored literal `2.0` has a value, which `atomVal4` (F4's
`hsv`) does not give. -/
theorem hsv_two : (Equiv.Sim.OpdF5.atomVal5 Maps.empty Maps.empty (some dblT) (.EXP_Float two)).isSome
    ∧ Equiv.Sim.LocalsLive4.atomVal4 Maps.empty Maps.empty (some dblT) (.EXP_Float two) = none := by
  decide +kernel

end Examples

end Equiv.Whole.WalkLeafF5
