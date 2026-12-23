import Equiv.Whole.F6TypingCorr
import Equiv.Whole.UBFreeF4VPOCtxReach
import Equiv.Whole.PrefixLockDefBmap
import Equiv.Whole.WalkLeafF5
import Equiv.Whole.CallGlue

/-!
# `store_noPtr` and `addrObs_noPtr` from a typed frame

This file proves `F6Typing.store_noPtr_stmt` and `addrObs_noPtr_stmt` **from a typed frame**:
`FrmTyped q x.top (locals x.st)`. That is, the top frame belongs to a live definition `d`, it is at
a block reachable from `init` (`reachIds`), and its locals fit `tyEnv q d` (`EnvFits`).
`FrmTyped` along `Reach6` is in `F6TypingLocalsFit.lean`. With it,
`store_noPtr_of` and `addrObs_noPtr_of` close the two statements.

* **Values.** At every type `t`:
  - `poison_of_dtyp t` fits `t` (`fitsD_poison`);
  - at an F5 register type (`tyD5`), so not `b`, `default_dvalue_of_dtyp t` fits `t`
    (`fitsD_default`).

  At a type with no `ptr` leaf (`noPtrTy`: `memTyD5`, `intTyD` and `vecIntD` types), a fitting
  value has no pointer and no `DVALUE_B` leaf (`noPtr_of_fits`).
* **Atoms** (`atom_fits`). An F5 atom (`atomD5`) at a `tyD5` type that `opTyOk` accepts evaluates,
  in a state whose locals fit the environment and whose globals are pointers (`GlobPtrs`), to a
  value that fits its type.
* **The head instruction** (`head_typed`). `TyOkD` (`tyOk_of_corrP`) checks the operands of each
  instruction of each reachable block of each live definition, and `f5frD?` (`lower_F5`) checks the
  instruction's shape (`instrOkD5`).
-/

namespace Equiv.Whole.F6Typing

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Syntax.RawIdMaps
open Vellvm.Semantics.TopLevel
open Vellvm.Semantics.EOU
open Equiv.Sim.VInstr
open Equiv.Corr (CorrP)
open Equiv.Whole.RunHypF3 (FTab VInstrT VPos EvalTo ptrOf)
open Equiv.Whole.RelF4 (KeepS GlobPtrs vrun_bind_ret vrun_ret_ret vrun_eou_ret vrun_lread_ret
  vrun_gread_ret)
open Equiv.Whole.F6

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-! ## The frame invariant -/

/-- **A typed frame**: the frame's block map is that of a live definition `d` of `q`, its current
block is reachable in `d` (`reachIds`, so `TyOkD` checks it), and the locals `l` fit `tyEnv q d`.
This is `FrmFits` plus liveness and reachability, all about one `d`. -/
def FrmTyped (q : mcfg dtyp) (fr : Equiv.Whole.RunHypF3.VFrm)
    (l : Vellvm.Semantics.Handlers.Local.local_env) : Prop :=
  ∃ d ∈ q.m_definitions, fr.bmap = ocfg_map (blks (df_instrs d)) ∧ liveD q d = true ∧
    fr.cur ∈ reachIds (blks (df_instrs d)) (init (df_instrs d)) ∧ EnvFits (tyEnv q d) l

theorem FrmTyped.frmFits {q : mcfg dtyp} {fr : Equiv.Whole.RunHypF3.VFrm}
    {l : Vellvm.Semantics.Handlers.Local.local_env} (h : FrmTyped q fr l) : FrmFits q fr l :=
  let ⟨d, hd, hbm, _, _, hE⟩ := h
  ⟨d, hd, hbm, hE⟩

/-! ## Types without a pointer leaf -/

mutual
/-- **No `ptr` leaf** in a type. -/
def noPtrTy : dtyp → Bool
  | DTYPE_Base DTYPE_Pointer => false
  | DTYPE_Base _ => true
  | DTYPE_Struct _ ts => noPtrTyL ts
  | DTYPE_Array _ _ t => noPtrTy t
def noPtrTyL : List dtyp → Bool
  | [] => true
  | t :: ts => noPtrTy t && noPtrTyL ts
end

mutual
theorem noPtrTy_of_memTyD5 : ∀ t : dtyp, Equiv.Corr.memTyD5 t = true → noPtrTy t = true
  | DTYPE_Base b, h => by cases b <;> first | rfl | simp [Equiv.Corr.memTyD5] at h
  | DTYPE_Struct p ts, h => by
    cases p
    · simp only [Equiv.Corr.memTyD5, Bool.and_eq_true] at h
      exact noPtrTyL_of_memTyD5L ts h.2
    · simp [Equiv.Corr.memTyD5] at h
  | DTYPE_Array v n t, h => by
    cases v
    · simp only [Equiv.Corr.memTyD5, Bool.and_eq_true] at h
      exact noPtrTy_of_memTyD5 t h.2
    · cases t with
      | DTYPE_Base b => cases b <;> first | rfl | simp [Equiv.Corr.memTyD5] at h
      | _ => simp [Equiv.Corr.memTyD5] at h
theorem noPtrTyL_of_memTyD5L : ∀ ts : List dtyp, Equiv.Corr.memTyD5L ts = true → noPtrTyL ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [Equiv.Corr.memTyD5L, Bool.and_eq_true] at h
    simp [noPtrTyL, noPtrTy_of_memTyD5 t h.1, noPtrTyL_of_memTyD5L ts h.2]
end

mutual
theorem tyD5_of_memTyD5 : ∀ t : dtyp, Equiv.Corr.memTyD5 t = true → Equiv.Corr.tyD5 t = true
  | DTYPE_Base b, h => by
    cases b with
    | DTYPE_FP fp => cases fp <;> first | rfl | simp [Equiv.Corr.memTyD5] at h
    | _ => first | rfl | simp [Equiv.Corr.memTyD5] at h
  | DTYPE_Struct p ts, h => by
    cases p
    · simp only [Equiv.Corr.memTyD5, Bool.and_eq_true] at h
      simp only [Equiv.Corr.tyD5]
      exact tyD5L_of_memTyD5L ts h.2
    · simp [Equiv.Corr.memTyD5] at h
  | DTYPE_Array v n t, h => by
    cases v
    · simp only [Equiv.Corr.memTyD5, Bool.and_eq_true] at h
      simp only [Equiv.Corr.tyD5]
      exact tyD5_of_memTyD5 t h.2
    · cases t with
      | DTYPE_Base b => cases b <;> first | rfl | simp [Equiv.Corr.memTyD5] at h
      | _ => simp [Equiv.Corr.memTyD5] at h
theorem tyD5L_of_memTyD5L : ∀ ts : List dtyp, Equiv.Corr.memTyD5L ts = true →
    Equiv.Corr.tyD5L ts = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [Equiv.Corr.memTyD5L, Bool.and_eq_true] at h
    simp [Equiv.Corr.tyD5L, tyD5_of_memTyD5 t h.1, tyD5L_of_memTyD5L ts h.2]
end

theorem tyD5L_mem : ∀ {ts : List dtyp}, Equiv.Corr.tyD5L ts = true → ∀ t ∈ ts, Equiv.Corr.tyD5 t = true
  | [], _, _, h => by cases h
  | u :: us, h, t, ht => by
    simp only [Equiv.Corr.tyD5L, Bool.and_eq_true] at h
    rcases List.mem_cons.1 ht with rfl | ht
    · exact h.1
    · exact tyD5L_mem h.2 t ht

theorem tyD5_arr {v : Bool} {n : N} {t : dtyp} (h : Equiv.Corr.tyD5 (DTYPE_Array v n t) = true) :
    Equiv.Corr.tyD5 t = true := by
  cases v
  · simpa [Equiv.Corr.tyD5] using h
  · cases t with
    | DTYPE_Base b => cases b <;> first | rfl | simp [Equiv.Corr.tyD5] at h
    | _ => simp [Equiv.Corr.tyD5] at h

/-! ## Values that fit -/

theorem fitsDA_replicate (t : dtyp) (w : dvalue) (h : fitsD t w = true) :
    ∀ k, fitsDA t (List.replicate k w) = true
  | 0 => rfl
  | k + 1 => by simp [List.replicate, fitsDA, h, fitsDA_replicate t w h k]

theorem fitsD_poisonBase (t : dtyp) : fitsD t (DVALUE_Base DVALUE_Poison) = true := by
  cases t with
  | DTYPE_Base b => cases b <;> rfl
  | _ => rfl

theorem fitsD_empty (t : dtyp) : fitsD t (empty_dvalue_of_dtyp t) = true := by
  induction t using empty_dvalue_of_dtyp.induct with
  | case1 b => rw [empty_dvalue_of_dtyp]; exact fitsD_poisonBase _
  | case2 p fs ih =>
    rw [empty_dvalue_of_dtyp]
    simp only [fitsD]
    induction fs with
    | nil => rfl
    | cons f fs ihf =>
      simp only [List.map, fitsDL, Bool.and_eq_true]
      exact ⟨ih f (List.mem_cons_self ..), ihf fun x hx => ih x (List.mem_cons_of_mem _ hx)⟩
  | case3 v sz t ih =>
    rw [empty_dvalue_of_dtyp]
    simp only [fitsD]
    exact fitsDA_replicate _ _ ih _

/-- **`poison` (and `undef`) fits every type.** -/
theorem fitsD_poison (t : dtyp) : fitsD t (poison_of_dtyp t) = true := by
  unfold poison_of_dtyp; split
  · exact fitsD_empty t
  · exact fitsD_poisonBase t

theorem fitsDL_default (fs : List dtyp) : ∀ vs : List dvalue,
    (∀ a ∈ fs, ∀ w, default_dvalue_of_dtyp a = raise_ret w →
      fitsD a w = true) →
    Vellvm.Utils.ListUtil.map_monad default_dvalue_of_dtyp fs =
      raise_ret vs → fitsDL fs vs = true := by
  induction fs with
  | nil => intro vs _ h; cases h; rfl
  | cons a fs ih =>
    intro vs hf h
    simp only [Vellvm.Utils.ListUtil.map_monad] at h
    cases hfa : default_dvalue_of_dtyp a with
    | raise_ret b =>
      rw [hfa] at h
      cases hm : Vellvm.Utils.ListUtil.map_monad
          default_dvalue_of_dtyp fs with
      | raise_ret bs =>
        rw [hm] at h; cases h
        simp only [fitsDL, Bool.and_eq_true]
        exact ⟨hf a (List.mem_cons_self ..) b hfa,
          ih bs (fun x hx => hf x (List.mem_cons_of_mem _ hx)) hm⟩
      | _ => rw [hm] at h; cases h
    | _ => rw [hfa] at h; cases h

/-- **`zeroinitializer` fits an F5 register type** (`tyD5`: not `b`, whose default is a
`DVALUE_B`). -/
theorem fitsD_default (t : dtyp) : ∀ v, Equiv.Corr.tyD5 t = true →
    default_dvalue_of_dtyp t = raise_ret v →
    fitsD t v = true := by
  induction t using default_dvalue_of_dtyp.induct with
  | case1 b =>
    intro v ht hv
    rw [default_dvalue_of_dtyp] at hv
    cases b with
    | DTYPE_Pointer => cases hv; rfl
    | DTYPE_FP fp => cases fp <;> (cases hv <;> rfl)
    | DTYPE_B sz => simp [Equiv.Corr.tyD5] at ht
    | _ => cases hv <;> rfl
  | case2 pk fs ih =>
    intro v ht hv
    rw [default_dvalue_of_dtyp] at hv
    have hts : Equiv.Corr.tyD5L fs = true := by
      cases pk
      · simpa [Equiv.Corr.tyD5] using ht
      · simp [Equiv.Corr.tyD5] at ht
    cases hm : Vellvm.Utils.ListUtil.map_monad
        default_dvalue_of_dtyp fs with
    | raise_ret vs =>
      rw [hm] at hv; cases hv
      simp only [fitsD]
      exact fitsDL_default fs vs (fun a ha w hw => ih a ha w (tyD5L_mem hts a ha) hw) hm
    | _ => rw [hm] at hv; cases hv
  | case3 vc sz t ih =>
    intro v ht hv
    rw [default_dvalue_of_dtyp] at hv
    cases hm : default_dvalue_of_dtyp t with
    | raise_ret w =>
      rw [hm] at hv; cases hv
      simp only [fitsD]
      rw [Equiv.Sim.InstrF2.repeat_acc_eq]
      exact fitsDA_replicate _ _ (ih w (tyD5_arr ht) hm) _
    | _ => rw [hm] at hv; cases hv

/-! ## A fitting value at a pointer-free type -/

mutual
/-- **At a type with no `ptr` leaf, a fitting value has no pointer and no `DVALUE_B` leaf.** -/
theorem noPtr_of_fits : ∀ (t : dtyp) (v : dvalue), noPtrTy t = true → fitsD t v = true →
    ptrLeaves v = [] ∧ noBV v = true
  | DTYPE_Base b, DVALUE_Base c, ht, hf => by
    cases b <;> (try simp [noPtrTy] at ht) <;> (cases c <;> simp_all [fitsD, plainBase, ptrLeaves, noBV])
  | DTYPE_Base b, DVALUE_Struct _ _, _, hf => by cases b <;> simp [fitsD] at hf
  | DTYPE_Base b, DVALUE_Array _ _, _, hf => by cases b <;> simp [fitsD] at hf
  | DTYPE_Struct _ ts, DVALUE_Struct _ vs, ht, hf => by
    simp only [noPtrTy] at ht; simp only [fitsD] at hf
    have := noPtr_of_fitsL ts vs ht hf
    exact ⟨by simpa [ptrLeaves] using this.1, by simpa [noBV] using this.2⟩
  | DTYPE_Array _ _ t, DVALUE_Array _ vs, ht, hf => by
    simp only [noPtrTy] at ht; simp only [fitsD] at hf
    have := noPtr_of_fitsA t vs ht hf
    exact ⟨by simpa [ptrLeaves] using this.1, by simpa [noBV] using this.2⟩
  | DTYPE_Struct _ _, DVALUE_Base c, _, hf => by cases c <;> simp_all [fitsD, ptrLeaves, noBV]
  | DTYPE_Array _ _ _, DVALUE_Base c, _, hf => by cases c <;> simp_all [fitsD, ptrLeaves, noBV]
  | DTYPE_Struct _ _, DVALUE_Array _ _, _, hf => by simp [fitsD] at hf
  | DTYPE_Array _ _ _, DVALUE_Struct _ _, _, hf => by simp [fitsD] at hf
theorem noPtr_of_fitsL : ∀ (ts : List dtyp) (vs : List dvalue), noPtrTyL ts = true →
    fitsDL ts vs = true → ptrLeaves.ptrLeavesL vs = [] ∧ noBVL vs = true
  | [], [], _, _ => ⟨rfl, rfl⟩
  | t :: ts, v :: vs, ht, hf => by
    simp only [noPtrTyL, Bool.and_eq_true] at ht
    simp only [fitsDL, Bool.and_eq_true] at hf
    have h1 := noPtr_of_fits t v ht.1 hf.1
    have h2 := noPtr_of_fitsL ts vs ht.2 hf.2
    simp [ptrLeaves.ptrLeavesL, noBVL, h1.1, h1.2, h2.1, h2.2]
  | [], _ :: _, _, hf => by simp [fitsDL] at hf
  | _ :: _, [], _, hf => by simp [fitsDL] at hf
theorem noPtr_of_fitsA (t : dtyp) : ∀ (vs : List dvalue), noPtrTy t = true →
    fitsDA t vs = true → ptrLeaves.ptrLeavesL vs = [] ∧ noBVL vs = true
  | [], _, _ => ⟨rfl, rfl⟩
  | v :: vs, ht, hf => by
    simp only [fitsDA, Bool.and_eq_true] at hf
    have h1 := noPtr_of_fits t v ht hf.1
    have h2 := noPtr_of_fitsA t vs ht hf.2
    simp [ptrLeaves.ptrLeavesL, noBVL, h1.1, h1.2, h2.1, h2.2]
end

/-! ## A fitting value has no `DVALUE_B` leaf, at every type -/

mutual
/-- **At every type, a fitting value has no `DVALUE_B` leaf** (`fitsD` admits a `DVALUE_B` at no
base type: at `ptr` only a pointer or `poison`, elsewhere a `plainBase`). Unlike `noPtr_of_fits`,
no `noPtrTy` premise: `ptr` leaves may be pointers. -/
theorem fitsD_noBV : ∀ (t : dtyp) (v : dvalue), fitsD t v = true → noBV v = true
  | DTYPE_Base b, DVALUE_Base c, hf => by
    cases c with
    | DVALUE_B _ _ => cases b <;> simp [fitsD, plainBase] at hf
    | _ => rfl
  | DTYPE_Struct _ ts, DVALUE_Struct _ vs, hf => by
    simp only [fitsD] at hf; simpa [noBV] using fitsDL_noBV ts vs hf
  | DTYPE_Array _ _ t, DVALUE_Array _ vs, hf => by
    simp only [fitsD] at hf; simpa [noBV] using fitsDA_noBV t vs hf
  | DTYPE_Base b, DVALUE_Struct _ _, hf => by cases b <;> simp [fitsD] at hf
  | DTYPE_Base b, DVALUE_Array _ _, hf => by cases b <;> simp [fitsD] at hf
  | DTYPE_Struct _ _, DVALUE_Base c, hf => by cases c <;> simp_all [fitsD, noBV]
  | DTYPE_Array _ _ _, DVALUE_Base c, hf => by cases c <;> simp_all [fitsD, noBV]
  | DTYPE_Struct _ _, DVALUE_Array _ _, hf => by simp [fitsD] at hf
  | DTYPE_Array _ _ _, DVALUE_Struct _ _, hf => by simp [fitsD] at hf
theorem fitsDL_noBV : ∀ (ts : List dtyp) (vs : List dvalue), fitsDL ts vs = true → noBVL vs = true
  | [], [], _ => rfl
  | t :: ts, v :: vs, hf => by
    simp only [fitsDL, Bool.and_eq_true] at hf
    simp [noBVL, fitsD_noBV t v hf.1, fitsDL_noBV ts vs hf.2]
  | [], _ :: _, hf => by simp [fitsDL] at hf
  | _ :: _, [], hf => by simp [fitsDL] at hf
theorem fitsDA_noBV (t : dtyp) : ∀ (vs : List dvalue), fitsDA t vs = true → noBVL vs = true
  | [], _ => rfl
  | v :: vs, hf => by
    simp only [fitsDA, Bool.and_eq_true] at hf
    simp [noBVL, fitsD_noBV t v hf.1, fitsDA_noBV t vs hf.2]
end

theorem ptrOf_none_of_ptrLeaves {v : dvalue} (h : ptrLeaves v = []) : ptrOf v = none := by
  cases v with
  | DVALUE_Base b => cases b <;> simp_all [ptrLeaves, ptrOf]
  | _ => rfl

/-! ## Atoms -/

theorem fitsDA_of_fitsDL {u : dtyp} : ∀ {ts : List dtyp} {vs : List dvalue}, fitsDL ts vs = true →
    (∀ t ∈ ts, t = u) → fitsDA u vs = true
  | [], [], _, _ => rfl
  | t :: ts, v :: vs, hf, hu => by
    simp only [fitsDL, Bool.and_eq_true] at hf
    have := hu t (List.mem_cons_self ..); subst this
    simp [fitsDA, hf.1, fitsDA_of_fitsDL hf.2 fun x hx => hu x (List.mem_cons_of_mem _ hx)]
  | [], _ :: _, hf, _ | _ :: _, [], hf, _ => by simp [fitsDL] at hf

/-- An aggregate literal's canonical value: `poison`, or the aggregate of its fields. -/
theorem canon_cases (dt : dtyp) (vs : List dvalue) :
    canonicalize_agg dt vs = DVALUE_Base DVALUE_Poison ∨
      (∃ p ts, dt = DTYPE_Struct p ts ∧ canonicalize_agg dt vs = DVALUE_Struct p vs) ∨
      (∃ v n u, dt = DTYPE_Array v n u ∧ canonicalize_agg dt vs = DVALUE_Array v vs) := by
  unfold canonicalize_agg
  split
  · exact .inl rfl
  · cases dt with
    | DTYPE_Base _ => exact .inl rfl
    | DTYPE_Struct p ts => exact .inr (.inl ⟨p, ts, rfl, rfl⟩)
    | DTYPE_Array v n u => exact .inr (.inr ⟨v, n, u, rfl, rfl⟩)

/-- `atomD` atoms are `atomD5` atoms. -/
theorem atomD5_of_atomD (gl : List global_id) {e : exp dtyp} (h : Equiv.Corr.atomD e = true) :
    Equiv.Corr.atomD5 gl e = true := by
  cases e with
  | EXP_Ident i => cases i <;> simp_all [Equiv.Corr.atomD, Equiv.Corr.atomD5]
  | _ => simp_all [Equiv.Corr.atomD, Equiv.Corr.atomD5]

section Atoms
open Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Intrinsics
open Equiv.Sim.InstrF2

mutual
/-- **An F5 atom that `opTyOk` accepts at an F5 register type evaluates to a value that fits the
type**, in a state whose locals fit the environment and whose globals are pointers. -/
theorem atom_fits (ctx : CallE ~> CFGtop) (q : mcfg dtyp) (x : VPos) (hgp : GlobPtrs q x)
    (env : List (raw_id × dtyp)) (hE : EnvFits env (Equiv.Sim.VInstr.locals x.st))
    (t : dtyp) (e : exp dtyp) (ht : Equiv.Corr.tyD5 t = true)
    (ha : Equiv.Corr.atomD5 (Equiv.Corr.globNamesD q) e = true) (ho : opTyOk env (t, e) = true)
    (s1 : FusedS) (v : dvalue)
    (hev : TauTo (VRun ctx (denote_exp' (some t) e) x.st) (Ret (s1, v))) : fitsD t v = true := by
  cases e with
  | EXP_Ident i =>
    cases i with
    | ID_Global g =>
      rw [Equiv.Sim.Call.denote_exp'_global] at hev
      have hl := vrun_gread_ret hev
      obtain ⟨p, hp⟩ := hgp g (by simpa [Equiv.Corr.atomD5] using ha)
      rw [hp] at hl; cases hl
      have := dtEq_eq (by simpa [opTyOk] using ho); subst this; rfl
    | ID_Local y =>
      rw [denote_exp'_local] at hev
      have hl := vrun_lread_ret hev
      cases hy : envTy env y with
      | none => simp [opTyOk, hy] at ho
      | some u =>
        have htu : t = u := dtEq_eq (by simpa [opTyOk, hy] using ho)
        subst htu
        exact hE y v t hl hy
  | EXP_Integer n =>
    rw [denote_exp'_int] at hev
    obtain ⟨hr, -⟩ := vrun_eou_ret hev
    unfold denote_int_syntax_as_int at hr
    split at hr
    · cases hr; rfl
    · cases hr; rfl
    · simp [Equiv.Corr.tyD5] at ht
    · cases hr
  | EXP_Float f =>
    rw [Equiv.Sim.OpdF5.denote_exp'_float] at hev
    obtain ⟨hr, -⟩ := vrun_eou_ret hev
    unfold denote_float_syntax_as_float at hr
    split at hr
    · split at hr
      · cases hr
      · cases hr; rfl
    · split at hr
      · cases hr
      · cases hr; rfl
    · cases hr
    · cases hr
  | EXP_Bool b =>
    have hv : v = DVALUE_Base (DVALUE_I 1 (if b then Vellvm.Semantics.VellvmIntegers.one
        else Vellvm.Semantics.VellvmIntegers.zero)) := by
      cases b
      · rw [denote_exp'_false] at hev; exact (vrun_ret_ret hev).1.symm
      · rw [denote_exp'_true] at hev; exact (vrun_ret_ret hev).1.symm
    subst hv
    cases t with
    | DTYPE_Base bt => cases bt <;> first | rfl | simp [opTyOk] at ho
    | _ => simp [opTyOk] at ho
  | EXP_Null =>
    rw [Equiv.Sim.InstrF3.denote_exp'_null] at hev
    obtain ⟨rfl, -⟩ := vrun_ret_ret hev
    have := dtEq_eq (by simpa [opTyOk] using ho); subst this; rfl
  | EXP_Zero_initializer =>
    rw [denote_exp'_zero] at hev
    obtain ⟨hr, -⟩ := vrun_eou_ret hev
    exact fitsD_default t v ht hr
  | EXP_Undef =>
    rw [denote_exp'_undef] at hev; obtain ⟨rfl, -⟩ := vrun_ret_ret hev; exact fitsD_poison t
  | EXP_Poison =>
    rw [denote_exp'_poison] at hev; obtain ⟨rfl, -⟩ := vrun_ret_ret hev; exact fitsD_poison t
  | EXP_Struct es =>
    rw [denote_exp'_struct] at hev
    obtain ⟨s', vs, h1, h2⟩ := vrun_bind_ret hev
    obtain ⟨rfl, -⟩ := vrun_ret_ret h2
    cases t with
    | DTYPE_Struct p ts =>
      simp only [opTyOk, Bool.and_eq_true] at ho
      have hts := dtEqL_eq ho.1; subst hts
      have hL := atomL_fits ctx q x hgp env hE es (by simpa [Equiv.Corr.atomD5] using ha) ho.2 s' vs h1
      rcases canon_cases (DTYPE_Struct false (es.map Prod.fst)) vs with h | ⟨p', ts', he, h⟩ | ⟨_, _, _, he, _⟩
      · rw [h]; rfl
      · rw [h]; simpa [fitsD] using hL
      · cases he
    | _ => simp [opTyOk] at ho
  | EXP_Array es =>
    rw [denote_exp'_array] at hev
    obtain ⟨s', vs, h1, h2⟩ := vrun_bind_ret hev
    obtain ⟨rfl, -⟩ := vrun_ret_ret h2
    cases t with
    | DTYPE_Array vc n u =>
      simp only [opTyOk, Bool.and_eq_true, List.all_eq_true] at ho
      have hL := atomL_fits ctx q x hgp env hE es (by simpa [Equiv.Corr.atomD5] using ha) ho.2 s' vs h1
      have hA := fitsDA_of_fitsDL hL fun t' ht' => by
        obtain ⟨f, hf, rfl⟩ := List.mem_map.1 ht'; exact dtEq_eq (ho.1 f hf)
      rcases canon_cases (array_typ_of_texps false es) vs with h | ⟨_, _, he, _⟩ | ⟨v', n', u', he, h⟩
      · rw [h]; rfl
      · cases he
      · rw [h]; simpa [fitsD] using hA
    | _ => simp [opTyOk] at ho
  | EXP_Vector es =>
    rw [denote_exp'_vector] at hev
    obtain ⟨s', vs, h1, h2⟩ := vrun_bind_ret hev
    obtain ⟨rfl, -⟩ := vrun_ret_ret h2
    cases t with
    | DTYPE_Array vc n u =>
      simp only [opTyOk, Bool.and_eq_true, List.all_eq_true] at ho
      have hL := atomL_fits ctx q x hgp env hE es (by simpa [Equiv.Corr.atomD5] using ha) ho.2 s' vs h1
      have hA := fitsDA_of_fitsDL hL fun t' ht' => by
        obtain ⟨f, hf, rfl⟩ := List.mem_map.1 ht'; exact dtEq_eq (ho.1 f hf)
      rcases canon_cases (array_typ_of_texps true es) vs with h | ⟨_, _, he, _⟩ | ⟨v', n', u', he, h⟩
      · rw [h]; rfl
      · cases he
      · rw [h]; simpa [fitsD] using hA
    | _ => simp [opTyOk] at ho
  | EXP_Cstring es =>
    rw [denote_exp'_cstring] at hev
    obtain ⟨s', vs, h1, h2⟩ := vrun_bind_ret hev
    obtain ⟨rfl, -⟩ := vrun_ret_ret h2
    cases t with
    | DTYPE_Array vc n u =>
      simp only [opTyOk, Bool.and_eq_true, List.all_eq_true] at ho
      have hL := atomL_fits ctx q x hgp env hE es (by simpa [Equiv.Corr.atomD5] using ha) ho.2 s' vs h1
      have hA := fitsDA_of_fitsDL hL fun t' ht' => by
        obtain ⟨f, hf, rfl⟩ := List.mem_map.1 ht'; exact dtEq_eq (ho.1 f hf)
      simpa [fitsD] using hA
    | _ => simp [opTyOk] at ho
  | _ => simp [Equiv.Corr.atomD5, Equiv.Corr.atomD] at ha
/-- `atom_fits` over a list of typed atoms (an aggregate literal's fields). -/
theorem atomL_fits (ctx : CallE ~> CFGtop) (q : mcfg dtyp) (x : VPos) (hgp : GlobPtrs q x)
    (env : List (raw_id × dtyp)) (hE : EnvFits env (Equiv.Sim.VInstr.locals x.st))
    (es : List (dtyp × exp dtyp)) (ha : Equiv.Corr.atomD5L (Equiv.Corr.globNamesD q) es = true)
    (ho : opTyOkL env es = true) (s1 : FusedS) (vs : List dvalue)
    (hev : TauTo (VRun ctx (Vellvm.Utils.ListUtil.map_monad (fun te => denote_exp' (some te.1) te.2) es)
      x.st) (Ret (s1, vs))) :
    fitsDL (es.map Prod.fst) vs = true := by
  match es, ha, ho with
  | [], _, _ =>
    simp only [Vellvm.Utils.ListUtil.map_monad, ITree.pure_eq] at hev
    obtain ⟨rfl, -⟩ := vrun_ret_ret hev
    rfl
  | (t, e) :: es, ha, ho =>
    simp only [Equiv.Corr.atomD5L, Bool.and_eq_true] at ha
    simp only [opTyOkL, Bool.and_eq_true] at ho
    simp only [Vellvm.Utils.ListUtil.map_monad, ITree.bind_eq, ITree.pure_eq] at hev
    obtain ⟨s', a, h1, h2⟩ := vrun_bind_ret hev
    have hs' := Equiv.Whole.WalkLeafF5.KeepS.atom5 ctx _ t e ha.1.2 _ _ _ h1; subst hs'
    obtain ⟨s'', as, h3, h4⟩ := vrun_bind_ret h2
    obtain ⟨rfl, -⟩ := vrun_ret_ret h4
    simp only [List.map, fitsDL, Bool.and_eq_true]
    exact ⟨atom_fits ctx q x hgp env hE t e ha.1.1 ha.1.2 ho.1 _ _ h1,
      atomL_fits ctx q x hgp env hE es ha.2 ho.2 _ _ h3⟩
end

end Atoms

/-! ## The head instruction of a typed frame -/

/-- **The head instruction of a `Reach4` position whose top frame is typed**: its operands pass
`opTyOk` in the environment of the frame's definition, whose locals the state fits, and the
instruction passes `instrOkD5`. -/
theorem head_typed {p : Equiv.Fragment.Prog} {F : FTab} {x : VPos}
    (hp : Equiv.Fragment.InF4 p ∨ Equiv.Fragment.InF5 p)
    (hty : TyOkD (Equiv.Corr.lower p) = true) (h4 : Equiv.Whole.GlueF4.Reach4 p F x)
    (hT : FrmTyped (Equiv.Corr.lower p) x.top (Equiv.Sim.VInstr.locals x.st))
    {iid : instr_id} {i : instr dtyp} {md : List (metadata dtyp)} {c : code dtyp}
    (hcode : x.top.code = ((iid, i), md) :: c) :
    ∃ d ∈ (Equiv.Corr.lower p).m_definitions,
      EnvFits (tyEnv (Equiv.Corr.lower p) d) (Equiv.Sim.VInstr.locals x.st) ∧
      (∀ o ∈ instrOperands i, opTyOk (tyEnv (Equiv.Corr.lower p) d) o = true) ∧
      Equiv.Corr.instrOkD5 false
        (Equiv.Corr.defNamesD (Equiv.Corr.lower p) ++ Equiv.Corr.declNamesD (Equiv.Corr.lower p))
        (Equiv.Corr.declNamesD (Equiv.Corr.lower p)) (Equiv.Corr.globNamesD (Equiv.Corr.lower p))
        (Equiv.Corr.hasAllocaD d) (iid, i) = true := by
  have hD : Equiv.Corr.f5frD? false (Equiv.Corr.lower p) = true :=
    Equiv.Corr.lower_F5 p (hp.elim Equiv.Fragment.InF4.inF5 id)
  obtain ⟨d, hd, hbm, hlive, hcur, hE⟩ := hT
  obtain ⟨b, pre, hb, hbc⟩ := (Equiv.Whole.PrefixLockCodeSuffix.Reach4.codeSuffix h4).1
  rw [hbm, Equiv.Whole.CallGlue.findBlock_ocfg_map] at hb
  have hvb : b ∈ blks (df_instrs d) := List.mem_of_find?_eq_some hb
  have hi : ((iid, i), md) ∈ b.blk_code := by rw [hbc, hcode]; simp
  have hok := (Equiv.Whole.InF5Facts.instrOkD5_of_f5frD hD hd hvb hi).1
  have hbR : b ∈ reachB (df_instrs d) := List.mem_filterMap.2 ⟨_, hcur, hb⟩
  have hdt : defTyOk (Equiv.Corr.lower p) d = true := by
    simp only [TyOkD, Bool.and_eq_true, List.all_eq_true] at hty
    simpa [hlive] using hty.1 d hd
  simp only [defTyOk, Bool.and_eq_true, List.all_eq_true] at hdt
  have hbi := (hdt.1 b hbR).1 _ hi
  simp only [Bool.and_eq_true, List.all_eq_true] at hbi
  exact ⟨d, hd, hE, hbi.1, hok⟩

/-! ## The two statements, from a typed top frame -/

/-- **`store_noPtr` from a typed top frame.** -/
theorem store_noPtr_of {p : Equiv.Fragment.Prog} {m : LLVM2Lean.IR.Module} {F : FTab} {x : VPos}
    {id : instr_id} {t : dtyp} {ev : exp dtyp} {pa : dtyp × exp dtyp}
    {anns : List (annotation dtyp)} {md : List (metadata dtyp)} {c : code dtyp} {v : dvalue}
    (hc : CorrP p m) (hp : Equiv.Fragment.InF4 p ∨ Equiv.Fragment.InF5 p) (hr : Reach6 p F x)
    (hT : FrmTyped (Equiv.Corr.lower p) x.top (Equiv.Sim.VInstr.locals x.st))
    (hcode : x.top.code = ((id, INSTR_Store (t, ev) pa anns), md) :: c)
    (hev : EvalTo F (some t) ev x.st v) : ptrLeaves v = [] ∧ noBV v = true := by
  have h4 := reach4_of_reach6 hr
  obtain ⟨d, -, hE, hops, hok⟩ := head_typed hp (tyOk_of_corrP p m hc hp) h4 hT hcode
  cases id with
  | IId _ => simp [Equiv.Corr.instrOkD5] at hok
  | IVoid _ =>
    simp only [Equiv.Corr.instrOkD5, Bool.and_eq_true] at hok
    have hmem := hok.1.1.1.1
    have hfit := atom_fits _ _ x (Equiv.Whole.UBFreeF4VecPadOnly.Reach4.globPtrs h4) _ hE t ev
      (tyD5_of_memTyD5 t hmem) hok.1.1.1.2 (hops _ (by simp [instrOperands])) _ v
      (Equiv.Whole.RunHypF3Reach.RunsTo.vrun hev)
    exact noPtr_of_fits t v (noPtrTy_of_memTyD5 t hmem) hfit

/-- **`addrObs_noPtr` from a typed top frame.** F4/F5 have no `ptrtoint`, and their `icmp` has an
integer (`intTyD`) or integer-vector (`vecIntD`) type, which has no `ptr` leaf. -/
theorem addrObs_noPtr_of {p : Equiv.Fragment.Prog} {m : LLVM2Lean.IR.Module} {F : FTab} {x : VPos}
    {o : dtyp × exp dtyp} {v : dvalue}
    (hc : CorrP p m) (hp : Equiv.Fragment.InF4 p ∨ Equiv.Fragment.InF5 p) (hr : Reach6 p F x)
    (hT : FrmTyped (Equiv.Corr.lower p) x.top (Equiv.Sim.VInstr.locals x.st))
    (ho : o ∈ headAddrObs x) (hev : EvalTo F (some o.1) o.2 x.st v) : ptrOf v = none := by
  have h4 := reach4_of_reach6 hr
  unfold headAddrObs at ho
  split at ho
  · rename_i iid t e t' md c hcode
    obtain ⟨d, -, -, -, hok⟩ := head_typed hp (tyOk_of_corrP p m hc hp) h4 hT hcode
    cases iid <;> simp [Equiv.Corr.instrOkD5, Equiv.Corr.opOkD5, Equiv.Corr.opOkD] at hok
  · rename_i iid ip cp t a b md c hcode
    obtain ⟨d, -, hE, hops, hok⟩ := head_typed hp (tyOk_of_corrP p m hc hp) h4 hT hcode
    have hoo : o = (t, a) ∨ o = (t, b) := by
      have := (List.mem_filter.1 ho).1; simpa using this
    have hoT : opTyOk (tyEnv (Equiv.Corr.lower p) d) o = true :=
      hops o (by rcases hoo with rfl | rfl <;> simp [instrOperands, opOperands])
    cases iid with
    | IVoid _ => simp [Equiv.Corr.instrOkD5] at hok
    | IId _ =>
      simp only [Equiv.Corr.instrOkD5, Equiv.Corr.opOkD5, Equiv.Corr.opOkD, Bool.or_eq_true,
        Bool.and_eq_true] at hok
      have key : (Equiv.Corr.tyD5 t = true ∧ noPtrTy t = true) ∧
          Equiv.Corr.atomD5 (Equiv.Corr.globNamesD (Equiv.Corr.lower p)) a = true ∧
          Equiv.Corr.atomD5 (Equiv.Corr.globNamesD (Equiv.Corr.lower p)) b = true := by
        rcases hok with ⟨⟨hi, ha⟩, hb⟩ | ⟨⟨hi, ha⟩, hb⟩
        · refine ⟨?_, atomD5_of_atomD _ ha, atomD5_of_atomD _ hb⟩
          cases t with
          | DTYPE_Base bt => cases bt <;> simp_all [Equiv.Corr.intTyD, Equiv.Corr.tyD5, noPtrTy]
          | _ => simp [Equiv.Corr.intTyD] at hi
        · refine ⟨?_, ha, hb⟩
          cases t with
          | DTYPE_Array vc n u =>
            cases vc
            · simp [Equiv.Corr.vecIntD] at hi
            · cases u with
              | DTYPE_Base bt => cases bt <;> simp_all [Equiv.Corr.vecIntD, Equiv.Corr.tyD5, noPtrTy]
              | _ => simp [Equiv.Corr.vecIntD] at hi
          | _ => simp [Equiv.Corr.vecIntD] at hi
      have hfit : fitsD o.1 v = true := by
        rcases hoo with rfl | rfl
        · exact atom_fits _ _ x (Equiv.Whole.UBFreeF4VecPadOnly.Reach4.globPtrs h4) _ hE t a
            key.1.1 key.2.1 hoT _ v (Equiv.Whole.RunHypF3Reach.RunsTo.vrun hev)
        · exact atom_fits _ _ x (Equiv.Whole.UBFreeF4VecPadOnly.Reach4.globPtrs h4) _ hE t b
            key.1.1 key.2.2 hoT _ v (Equiv.Whole.RunHypF3Reach.RunsTo.vrun hev)
      have hnp : noPtrTy o.1 = true := by rcases hoo with rfl | rfl <;> exact key.1.2
      exact ptrOf_none_of_ptrLeaves (noPtr_of_fits _ v hnp hfit).1
  · simp at ho

/-! ## The two statements, from `FrmTyped` along `Reach6` -/

/-- **The top frame is typed along `Reach6`** (`F6TypingLocalsFit.lean`, with the
reachability invariant `cur ∈ reachIds`). -/
def frmTyped_reach6_stmt : Prop :=
  ∀ (p : Equiv.Fragment.Prog) (m : LLVM2Lean.IR.Module) (F : FTab) (x : VPos), CorrP p m →
    (Equiv.Fragment.InF4 p ∨ Equiv.Fragment.InF5 p) → TyOkD (Equiv.Corr.lower p) = true →
    Reach6 p F x → FrmTyped (Equiv.Corr.lower p) x.top (Equiv.Sim.VInstr.locals x.st)

theorem store_noPtr_of_frmTyped (h : frmTyped_reach6_stmt) : store_noPtr_stmt :=
  fun p m F x _ _ _ _ _ _ _ _ hc hp hr hcode hev =>
    store_noPtr_of hc hp hr (h p m F x hc hp (tyOk_of_corrP p m hc hp) hr) hcode hev

theorem addrObs_noPtr_of_frmTyped (h : frmTyped_reach6_stmt) : addrObs_noPtr_stmt :=
  fun p m F x _ _ hc hp hr ho hev =>
    addrObs_noPtr_of hc hp hr (h p m F x hc hp (tyOk_of_corrP p m hc hp) hr) ho hev

/-! ## The shared `StoreNoBV` -/

/-- **`StoreNoBV` from `store_noPtr`'s second half** (F4/F5, under `CorrP`). -/
theorem storeNoBV_of_storeNoPtr (h : store_noPtr_stmt) {p : Equiv.Fragment.Prog}
    {m : LLVM2Lean.IR.Module} (hc : CorrP p m) (hp : Equiv.Fragment.InF4 p ∨ Equiv.Fragment.InF5 p) :
    StoreNoBV p :=
  fun F x id t ev pa anns md c v hr hcode hev => (h p m F x id t ev pa anns md c v hc hp hr hcode hev).2

/-- **`StoreNoBV` from the typed top frame along `Reach6`** (F4/F5, under `CorrP`): the plan's
discharge, through `store_noPtr_of_frmTyped`. -/
theorem storeNoBV_of_frmTyped (h : frmTyped_reach6_stmt) {p : Equiv.Fragment.Prog}
    {m : LLVM2Lean.IR.Module} (hc : CorrP p m) (hp : Equiv.Fragment.InF4 p ∨ Equiv.Fragment.InF5 p) :
    StoreNoBV p :=
  storeNoBV_of_storeNoPtr (store_noPtr_of_frmTyped h) hc hp

/-! ## Reachability: `reachIds` is closed, jumps stay in it, callees are live

Step lemmas for run induction: `reachIds_init`,
`reachIds_closed` (the fixpoint: `bs.length + 1` steps suffice, since each step that is not closed
finds a new block of `bs`), `jump_succ` (an F5 terminator jumps only to a `termSuccs`),
`reachIds_jump` (both), `liveD_main` and `liveD_callee` (the callee of a call in a reachable block
is in `callSites`). -/

section Reach
open Equiv.Whole.RunHypF3 (RunsTo)


/-- **`reachStep` by membership**: `S`, and the successors of the blocks the ids of `S` find. -/
theorem mem_reachStep {bs : List (block dtyp)} {S : List block_id} {x : block_id} :
    x ∈ reachStep bs S ↔ x ∈ S ∨ ∃ l ∈ S, ∃ b, Equiv.Corr.findBlock l bs = some b ∧
      x ∈ Equiv.Corr.termSuccs b.blk_term.1.2 := by
  simp only [reachStep, List.mem_append, List.mem_flatMap, List.mem_filterMap, List.mem_filter]
  constructor
  · rintro (hx | ⟨b, ⟨l, hl, hb⟩, hx, -⟩)
    · exact .inl hx
    · exact .inr ⟨l, hl, b, hb, hx⟩
  · rintro (hx | ⟨l, hl, b, hb, hx⟩)
    · exact .inl hx
    · by_cases hxS : x ∈ S
      · exact .inl hxS
      · refine .inr ⟨b, ⟨l, hl, hb⟩, hx, ?_⟩
        simpa [List.contains_iff_mem] using hxS

/-- `reachStep` is monotone in its set of ids. -/
theorem reachStep_mono {bs : List (block dtyp)} {A B : List block_id} (h : ∀ x ∈ A, x ∈ B) :
    ∀ x ∈ reachStep bs A, x ∈ reachStep bs B := by
  intro x hx
  rcases mem_reachStep.1 hx with hx | ⟨l, hl, b, hb, hx⟩
  · exact mem_reachStep.2 (.inl (h x hx))
  · exact mem_reachStep.2 (.inr ⟨l, h l hl, b, hb, hx⟩)

theorem reachIdsF_succ (bs : List (block dtyp)) :
    ∀ (k : Nat) (S : List block_id), reachIdsF bs (k + 1) S = reachStep bs (reachIdsF bs k S)
  | 0, _ => rfl
  | k + 1, S => by
    show reachIdsF bs (k + 1) (reachStep bs S) = _
    rw [reachIdsF_succ bs k (reachStep bs S)]; rfl

theorem sub_reachIdsF (bs : List (block dtyp)) :
    ∀ (k : Nat) (S : List block_id), ∀ x ∈ S, x ∈ reachIdsF bs k S
  | 0, _, _, hx => hx
  | k + 1, S, x, hx => sub_reachIdsF bs k (reachStep bs S) x (mem_reachStep.2 (.inl hx))

/-- **`init` is reachable.** -/
theorem reachIds_init (bs : List (block dtyp)) (init : block_id) : init ∈ reachIds bs init :=
  sub_reachIdsF bs _ [init] init (List.mem_singleton_self _)

theorem findBlock_spec {l : block_id} {bs : List (block dtyp)} {b : block dtyp}
    (h : Equiv.Corr.findBlock l bs = some b) : b ∈ bs ∧ b.blk_id = l := by
  unfold Equiv.Corr.findBlock at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

private theorem countP_lt_of {α : Type} {p q : α → Bool} :
    ∀ {l : List α}, (∀ x ∈ l, p x = true → q x = true) → (∃ x ∈ l, q x = true ∧ p x = false) →
      l.countP p < l.countP q
  | [], _, ⟨_, hx, _⟩ => absurd hx List.not_mem_nil
  | a :: l, h, ⟨x, hx, hq, hp⟩ => by
    have hle : l.countP p ≤ l.countP q :=
      List.countP_mono_left fun y hy => h y (List.mem_cons_of_mem _ hy)
    have ha := h a (List.mem_cons_self ..)
    simp only [List.countP_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · simp only [hq, hp]; simp; omega
    · have hlt := countP_lt_of (fun y hy => h y (List.mem_cons_of_mem _ hy)) ⟨x, hx, hq, hp⟩
      cases hpa : p a <;> cases hqa : q a <;> simp_all <;> omega

/-- The number of blocks of `bs` whose id is in `S`. -/
def foundCount (bs : List (block dtyp)) (S : List block_id) : Nat :=
  bs.countP fun b => S.contains b.blk_id

/-- **The pigeonhole step**: if step `k + 2` adds an id, step `k + 1` found a new block. -/
theorem foundCount_lt (bs : List (block dtyp)) (S : List block_id) (k : Nat)
    (h : ¬ ∀ x ∈ reachIdsF bs (k + 2) S, x ∈ reachIdsF bs (k + 1) S) :
    foundCount bs (reachIdsF bs k S) < foundCount bs (reachIdsF bs (k + 1) S) := by
  have h1 : reachIdsF bs (k + 1) S = reachStep bs (reachIdsF bs k S) := reachIdsF_succ bs k S
  have h2 : reachIdsF bs (k + 2) S = reachStep bs (reachIdsF bs (k + 1) S) :=
    reachIdsF_succ bs (k + 1) S
  have hsub : ∀ x ∈ reachIdsF bs k S, x ∈ reachIdsF bs (k + 1) S := fun x hx => by
    rw [h1]; exact mem_reachStep.2 (.inl hx)
  apply countP_lt_of
  · intro b _ hb
    simp only [List.contains_iff_mem] at hb ⊢
    exact hsub _ hb
  · apply Classical.byContradiction
    intro hno
    apply h
    intro x hx
    rw [h2] at hx
    rcases mem_reachStep.1 hx with hx | ⟨l, hl, b, hb, hx⟩
    · exact hx
    · have ⟨hbm, hbl⟩ := findBlock_spec hb
      by_cases hlk : l ∈ reachIdsF bs k S
      · rw [h1]; exact mem_reachStep.2 (.inr ⟨l, hlk, b, hb, hx⟩)
      · exfalso; apply hno
        refine ⟨b, hbm, ?_, ?_⟩
        · simpa [List.contains_iff_mem, hbl] using hl
        · simpa [List.contains_iff_mem, hbl] using hlk

theorem foundCount_le (bs : List (block dtyp)) (S : List block_id) : foundCount bs S ≤ bs.length :=
  List.countP_le_length

/-- Stability propagates: if step `j + 1` adds nothing, neither does step `j + 2`. -/
theorem reachIdsF_stable_succ (bs : List (block dtyp)) (S : List block_id) (j : Nat)
    (hj : ∀ x ∈ reachIdsF bs (j + 1) S, x ∈ reachIdsF bs j S) :
    ∀ x ∈ reachIdsF bs (j + 2) S, x ∈ reachIdsF bs (j + 1) S := by
  intro x hx
  rw [reachIdsF_succ bs (j + 1) S] at hx
  have := reachStep_mono (bs := bs) hj x hx
  rwa [← reachIdsF_succ bs j S] at this

theorem reachIdsF_stable_add (bs : List (block dtyp)) (S : List block_id) (j : Nat)
    (hj : ∀ x ∈ reachIdsF bs (j + 1) S, x ∈ reachIdsF bs j S) :
    ∀ d, ∀ x ∈ reachIdsF bs (j + d + 1) S, x ∈ reachIdsF bs (j + d) S
  | 0 => hj
  | d + 1 => reachIdsF_stable_succ bs S (j + d) (reachIdsF_stable_add bs S j hj d)

/-- If no step up to `k` is stable, step `k` found at least `k` blocks. -/
theorem le_foundCount (bs : List (block dtyp)) (S : List block_id) :
    ∀ k, (∀ j < k, ¬ ∀ x ∈ reachIdsF bs (j + 2) S, x ∈ reachIdsF bs (j + 1) S) →
      k ≤ foundCount bs (reachIdsF bs k S)
  | 0, _ => Nat.zero_le _
  | k + 1, h => by
    have h1 := le_foundCount bs S k fun j hj => h j (by omega)
    have h2 := foundCount_lt bs S k (h k (by omega))
    omega

/-- **The fixpoint**: step `bs.length + 2` adds nothing to step `bs.length + 1`. -/
theorem reachIdsF_fix (bs : List (block dtyp)) (S : List block_id) :
    ∀ x ∈ reachIdsF bs (bs.length + 2) S, x ∈ reachIdsF bs (bs.length + 1) S := by
  apply Classical.byContradiction
  intro hN
  have hns : ∀ j < bs.length + 1, ¬ ∀ x ∈ reachIdsF bs (j + 2) S, x ∈ reachIdsF bs (j + 1) S := by
    intro j hj hst
    apply hN
    obtain ⟨d, hd⟩ : ∃ d, bs.length + 1 = (j + 1) + d := ⟨bs.length - j, by omega⟩
    have := reachIdsF_stable_add bs S (j + 1) hst d
    have e1 : bs.length + 2 = j + 1 + d + 1 := by omega
    rw [e1, hd]; exact this
  have := le_foundCount bs S (bs.length + 1) hns
  have := foundCount_le bs (reachIdsF bs (bs.length + 1) S)
  omega

/-- **`reachIds` is closed** under `findBlock ∘ termSuccs`: the successors of a block that a
reachable id finds are reachable. `bs.length + 1` steps of `reachStep` reach the fixpoint, since
every step that is not yet closed finds a new block of `bs` (`foundCount_lt`), and `bs` has
`bs.length` blocks (`foundCount_le`). -/
theorem reachIds_closed {bs : List (block dtyp)} {i l t : block_id} {b : block dtyp}
    (hl : l ∈ reachIds bs i) (hb : Equiv.Corr.findBlock l bs = some b)
    (ht : t ∈ Equiv.Corr.termSuccs b.blk_term.1.2) : t ∈ reachIds bs i := by
  apply reachIdsF_fix bs [i]
  rw [reachIdsF_succ bs (bs.length + 1) [i]]
  exact mem_reachStep.2 (.inr ⟨l, hl, b, hb, ht⟩)

/-! ## A jump goes to a successor of its terminator -/

theorem select_switch_mem (v : dvalue) (dflt : block_id) :
    ∀ (sw : List (dvalue × block_id)) {t : block_id}, select_switch v dflt sw = raise_ret t →
      t = dflt ∨ ∃ e ∈ sw, e.2 = t
  | [], t, h => by cases h; exact .inl rfl
  | (w, id) :: sw, t, h => by
    unfold select_switch at h
    split at h
    · split at h
      · split at h
        · cases h; exact .inr ⟨_, List.mem_cons_self .., rfl⟩
        · rcases select_switch_mem _ dflt sw h with h | ⟨e, he, het⟩
          · exact .inl h
          · exact .inr ⟨e, List.mem_cons_of_mem _ he, het⟩
      · cases h
    · cases h

theorem switchTarget_mem {v : dvalue} {dflt t : block_id} {dests : List (tint_literal × block_id)}
    (h : switchTarget v dflt dests = raise_ret t) : t = dflt ∨ ∃ e ∈ dests, e.2 = t := by
  unfold switchTarget at h
  obtain ⟨sw, hsw, hsel⟩ := Equiv.Whole.RelF4.eou_bind_ret h
  rcases select_switch_mem v dflt sw hsel with h | ⟨e, he, het⟩
  · exact .inl h
  · right
    obtain ⟨a, ha, hfa⟩ := Equiv.Whole.RelF3.map_monad_EOU_mem _ dests sw hsw e he
    obtain ⟨⟨sz, x⟩, id⟩ := a
    obtain ⟨_, -, hk⟩ := Equiv.Whole.RelF4.eou_bind_ret hfa
    cases hk
    exact ⟨_, ha, het⟩

private theorem vrun_eou_noret {ctx : CallE ~> CFGtop} {X : Type} (r : EOU X)
    (hr : ∀ x, r ≠ raise_ret x) {s s1 : FusedS} {v : X}
    (h : TauTo (VRun ctx (EOU_to_itree r : CFGtop X) s) (Ret (s1, v))) : False :=
  hr v (Equiv.Whole.RelF4.vrun_eou_ret h).1

private theorem vrun_raiseUB_noret {ctx : CallE ~> CFGtop} {X : Type} (m : string) {s s1 : FusedS} {v : X}
    (h : TauTo (VRun ctx (raiseUB m : CFGtop X) s) (Ret (s1, v))) : False :=
  vrun_eou_noret (ctx := ctx) (raise_ub m) (fun _ => nofun) h

private theorem vrun_raise_noret {ctx : CallE ~> CFGtop} {X : Type} (m : string) {s s1 : FusedS} {v : X}
    (h : TauTo (VRun ctx (raise m : CFGtop X) s) (Ret (s1, v))) : False :=
  vrun_eou_noret (ctx := ctx) (raise_error m) (fun _ => nofun) h

/-- **A jump goes to a successor of its terminator**: an F5 terminator (`termOkD5`) that runs to
`.inl tgt` names `tgt` (`termSuccs`). -/
theorem jump_succ {gl : List global_id} {F : FTab} {t : (instr_id × terminator dtyp) × List (metadata dtyp)}
    {s s' : FusedS} {tgt : block_id} (hok : Equiv.Corr.termOkD5 gl t.1.2 = true)
    (hrun : RunsTo F (denote_terminator t) s (.inl tgt) s') :
    tgt ∈ Equiv.Corr.termSuccs t.1.2 := by
  have h := Equiv.Whole.RunHypF3Reach.RunsTo.vrun hrun
  obtain ⟨⟨iid, tm⟩, md⟩ := t
  cases tm with
  | TERM_Ret te =>
    obtain ⟨dt, e⟩ := te
    simp only [denote_terminator, ITree.bind_eq, ITree.pure_eq] at h
    obtain ⟨_, _, -, h2⟩ := Equiv.Whole.RelF4.vrun_bind_ret h
    cases (Equiv.Whole.RelF4.vrun_ret_ret h2).1
  | TERM_Ret_void =>
    simp only [denote_terminator, ITree.pure_eq] at h
    cases (Equiv.Whole.RelF4.vrun_ret_ret h).1
  | TERM_Br te b1 b2 =>
    obtain ⟨dt, e⟩ := te
    simp only [denote_terminator, ITree.bind_eq] at h
    obtain ⟨_, v, -, h2⟩ := Equiv.Whole.RelF4.vrun_bind_ret h
    simp only [Equiv.Corr.termSuccs]
    split at h2
    · split at h2
      · cases (Equiv.Whole.RelF4.vrun_ret_ret h2).1; simp
      · cases (Equiv.Whole.RelF4.vrun_ret_ret h2).1; simp
    · exact (vrun_raiseUB_noret _ h2).elim
    · exact (vrun_raise_noret _ h2).elim
  | TERM_Br_1 b =>
    simp only [denote_terminator, ITree.pure_eq] at h
    cases (Equiv.Whole.RelF4.vrun_ret_ret h).1
    simp [Equiv.Corr.termSuccs]
  | TERM_Switch te dflt dests =>
    obtain ⟨dt, e⟩ := te
    simp only [denote_terminator, ITree.bind_eq] at h
    obtain ⟨_, v, -, h2⟩ := Equiv.Whole.RelF4.vrun_bind_ret h
    split at h2
    · exact (vrun_raiseUB_noret _ h2).elim
    · obtain ⟨_, bid, h3, h4⟩ := Equiv.Whole.RelF4.vrun_bind_ret h2
      simp only [ITree.pure_eq] at h4
      cases (Equiv.Whole.RelF4.vrun_ret_ret h4).1
      have hsw := (Equiv.Whole.RelF4.vrun_eou_ret h3).1
      simp only [Equiv.Corr.termSuccs, List.mem_cons, List.mem_map]
      rcases switchTarget_mem hsw with h | h
      · exact .inl h
      · exact .inr h
  | TERM_Unreachable =>
    simp only [denote_terminator] at h
    exact (vrun_raiseUB_noret _ h).elim
  | _ => simp [Equiv.Corr.termOkD5, Equiv.Corr.termOkD] at hok

/-- The terminator of a block of an F5 definition passes `termOkD5`. -/
theorem termOkD5_of_f5frD {fr : Bool} {q : mcfg dtyp} (h : Equiv.Corr.f5frD? fr q = true)
    {d : definition dtyp (cfg dtyp)} (hd : d ∈ q.m_definitions) {b : block dtyp}
    (hb : b ∈ (df_instrs d).blks) :
    Equiv.Corr.termOkD5 (Equiv.Corr.globNamesD q) b.blk_term.1.2 = true := by
  have hok := Equiv.Whole.InF5Facts.defOkD5_of_f5frD h hd
  simp only [Equiv.Corr.defOkD5, Bool.and_eq_true, List.all_eq_true] at hok
  have hbk := hok.1.1.2 b hb
  simp only [Equiv.Corr.blockOkD5, Bool.and_eq_true] at hbk
  exact hbk.2.1

/-- **A jump from a reachable block stays reachable** (`jump_succ` then `reachIds_closed`). -/
theorem reachIds_jump {gl : List global_id} {F : FTab} {bs : List (block dtyp)} {i l tgt : block_id}
    {b : block dtyp} {s s' : FusedS} (hl : l ∈ reachIds bs i)
    (hb : Equiv.Corr.findBlock l bs = some b) (hok : Equiv.Corr.termOkD5 gl b.blk_term.1.2 = true)
    (hrun : RunsTo F (denote_terminator b.blk_term) s (.inl tgt) s') : tgt ∈ reachIds bs i :=
  reachIds_closed hl hb (jump_succ hok hrun)

/-! ## Live definitions -/

/-- A block that a reachable id finds is a reachable block (`reachB`). -/
theorem mem_reachB {c : cfg dtyp} {l : block_id} {b : block dtyp}
    (hl : l ∈ reachIds (blks c) (init c)) (hb : Equiv.Corr.findBlock l (blks c) = some b) :
    b ∈ reachB c :=
  List.mem_filterMap.2 ⟨l, hl, hb⟩

/-- **`@main` is live.** -/
theorem liveD_main (q : mcfg dtyp) {d : definition dtyp (cfg dtyp)}
    (h : Equiv.Fragment.isMain (dc_name (df_prototype d)) = true) : liveD q d = true := by
  simp [liveD, h]

/-- **The callee of a call in a reachable block of a definition is live.** -/
theorem liveD_callee {q : mcfg dtyp} {d dfg : definition dtyp (cfg dtyp)} {b : block dtyp}
    {id : instr_id} {dt : dtyp} {g : global_id} {args : List (texp dtyp × List param_attr)}
    {anns : List (annotation dtyp)} {obs : List (operand_bundle dtyp)} {md : List (metadata dtyp)}
    (hd : d ∈ q.m_definitions) (hb : b ∈ reachB (df_instrs d))
    (hi : ((id, INSTR_Call (dt, EXP_Ident (ID_Global g)) args anns obs), md) ∈ b.blk_code)
    (hg : dc_name (df_prototype dfg) = g) : liveD q dfg = true := by
  have hc : (g, dt, args.map fun a => a.1.1) ∈ callSites q := by
    simp only [callSites, List.mem_flatMap, List.mem_filterMap]
    exact ⟨d, hd, b, hb, _, hi, rfl⟩
  simp only [liveD, Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
  exact .inr ⟨_, hc, hg.symm⟩

end Reach

end Equiv.Whole.F6Typing
