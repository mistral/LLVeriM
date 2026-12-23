import Equiv.Whole.F6Typing

/-!
# `tyOk_of_corrP`

Proof of `F6Typing.tyOk_of_corrP_stmt`: on F4/F5, a module accepted by LLVM2Lean's `m.check` and
related to `p` by `CorrP` lowers to a Vellvm program that passes `TyOkD`.

The proof goes up by level:
- operands (`ConstRel`/`OpdRel` pass `opTyOk`);
- instructions, code and terminators;
- φ edges and blocks;
- the environment of a function;
- each function on its reachable blocks (`reachB`, through `findBlock ∘ termSuccs`);
- call sites (`callTyOk`);
- the assembly from `CorrWith` (`tyOk_of_corrWith`);
- the fragment wrapper `tyOk_of_corrP`.
-/

namespace Equiv.Whole.F6Typing

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Equiv.Corr (ConstRel ConstsRel OpdRel)

mutual
theorem dtEq_refl : ∀ t : dtyp, dtEq t t = true
  | DTYPE_Base a => by simp [dtEq]
  | DTYPE_Struct p ts => by simp [dtEq, dtEqL_refl ts]
  | DTYPE_Array v n t => by simp [dtEq, dtEq_refl t]
theorem dtEqL_refl : ∀ ts : List dtyp, dtEqL ts ts = true
  | [] => rfl
  | t :: ts => by simp [dtEqL, dtEq_refl t, dtEqL_refl ts]
end

mutual
theorem dtEq_eq : ∀ {t u : dtyp}, dtEq t u = true → t = u
  | DTYPE_Base a, DTYPE_Base b, h => by simp [dtEq] at h; rw [h]
  | DTYPE_Struct p ts, DTYPE_Struct p' us, h => by
      simp only [dtEq, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1, dtEqL_eq h.2]
  | DTYPE_Array v n t, DTYPE_Array v' n' u, h => by
      simp only [dtEq, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      rw [h.1.1, h.1.2, dtEq_eq h.2]
  | DTYPE_Base _, DTYPE_Struct _ _, h | DTYPE_Base _, DTYPE_Array _ _ _, h
  | DTYPE_Struct _ _, DTYPE_Base _, h | DTYPE_Struct _ _, DTYPE_Array _ _ _, h
  | DTYPE_Array _ _ _, DTYPE_Base _, h | DTYPE_Array _ _ _, DTYPE_Struct _ _, h => by
      simp [dtEq] at h
theorem dtEqL_eq : ∀ {ts us : List dtyp}, dtEqL ts us = true → ts = us
  | [], [], _ => rfl
  | t :: ts, u :: us, h => by
      simp only [dtEqL, Bool.and_eq_true] at h
      rw [dtEq_eq h.1, dtEqL_eq h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [dtEqL] at h
end

theorem dtEq_iff {t u : dtyp} : dtEq t u = true ↔ t = u :=
  ⟨dtEq_eq, fun h => h ▸ dtEq_refl t⟩

theorem dtEqL_iff {ts us : List dtyp} : dtEqL ts us = true ↔ ts = us :=
  ⟨dtEqL_eq, fun h => h ▸ dtEqL_refl ts⟩

mutual
/-- A `ConstRel` constant passes `opTyOk` in every environment. -/
theorem opTyOk_of_constRel {m : LLVM2Lean.IR.Module} (env : List (raw_id × dtyp)) :
    ∀ {dt : dtyp} {e : exp dtyp} {c : LLVM2Lean.IR.Const}, ConstRel m dt e c → opTyOk env (dt, e) = true
  | _, _, _, .int => by simp [opTyOk]
  | _, _, _, .bool => by simp [opTyOk]
  | _, _, _, .undef _ => by cases ‹dtyp› <;> simp [opTyOk]
  | _, _, _, .poison _ => by cases ‹dtyp› <;> simp [opTyOk]
  | _, _, _, .zero _ _ => by cases ‹dtyp› <;> simp [opTyOk]
  | _, _, _, .null => by simp [opTyOk, dtEq_refl]
  | _, _, _, .fp _ _ => by simp [opTyOk]
  | _, _, _, .func _ _ => by simp [opTyOk, dtEq_refl]
  | _, _, _, .global _ _ => by simp [opTyOk, dtEq_refl]
  | _, _, _, .decl _ _ _ => by simp [opTyOk, dtEq_refl]
  | _, _, _, .struct hd hs => by
      subst hd; simp [opTyOk, dtEqL_refl, opTyOkL_of_constsRel env hs]
  | _, _, _, .packedStruct hd hs => by
      subst hd; simp [opTyOk, dtEqL_refl, opTyOkL_of_constsRel env hs]
  | _, _, _, .array _ hx _ _ hs => by
      simp only [opTyOk, Bool.and_eq_true, List.all_eq_true, opTyOkL_of_constsRel env hs, and_true]
      intro f hf; rw [hx f hf]; exact dtEq_refl _
  | _, _, _, .cstring _ hx _ hs => by
      simp only [opTyOk, Bool.and_eq_true, List.all_eq_true, opTyOkL_of_constsRel env hs, and_true]
      intro f hf; rw [hx f hf]; exact dtEq_refl _
  | _, _, _, .vector _ hx _ hs => by
      simp only [opTyOk, Bool.and_eq_true, List.all_eq_true, opTyOkL_of_constsRel env hs, and_true]
      intro f hf; rw [hx f hf]; exact dtEq_refl _
  | _, _, _, .splat _ _ _ _ => by simp [opTyOk]
theorem opTyOkL_of_constsRel {m : LLVM2Lean.IR.Module} (env : List (raw_id × dtyp)) :
    ∀ {es : List (dtyp × exp dtyp)} {cs : List LLVM2Lean.IR.Const}, ConstsRel m es cs →
      opTyOkL env es = true
  | _, _, .nil => by simp [opTyOkL]
  | _, _, .cons h hs => by
      simp [opTyOkL, opTyOk_of_constRel env h, opTyOkL_of_constsRel env hs]
end

/-! ## Locals: the scope typing invariant -/

/-- **The scope `sc` is typed by `env` against LLVM2Lean's context `Γ`**: one entry per level, and a
level whose slot is the Vellvm local `x` has, in `env`, a Vellvm type related to its `Γ` type. -/
def ScopeTy (env : List (raw_id × dtyp)) (sc : Equiv.Corr.Scope) (Γ : LLVM2Lean.IR.Ctx) : Prop :=
  sc.length = Γ.size ∧
  ∀ (lvl : Nat) (x : raw_id) (t : LLVM2Lean.IR.Ty), sc[lvl]? = some (some x) → Γ[lvl]? = some t →
    ∃ dt, envTy env x = some dt ∧ Equiv.Bridge.TyRel dt t

theorem ScopeTy.push {env : List (raw_id × dtyp)} {sc : Equiv.Corr.Scope} {Γ : LLVM2Lean.IR.Ctx}
    (h : ScopeTy env sc Γ) (s : Option raw_id) (t : LLVM2Lean.IR.Ty)
    (hs : ∀ x, s = some x → ∃ dt, envTy env x = some dt ∧ Equiv.Bridge.TyRel dt t) :
    ScopeTy env (sc ++ [s]) (Γ.push t) := by
  refine ⟨by simp [h.1], fun lvl x u hx hu => ?_⟩
  by_cases hl : lvl < sc.length
  · rw [List.getElem?_append_left hl] at hx
    have hl' : lvl < Γ.size := h.1 ▸ hl
    rw [Array.getElem?_push, ite_eq_right (show ¬ lvl = Γ.size by omega)] at hu
    exact h.2 lvl x u hx hu
  · have hlen := (List.getElem?_eq_some_iff.1 hx).1
    simp at hlen
    have he : lvl = sc.length := by omega
    subst he
    rw [List.getElem?_append_right (Nat.le_refl _)] at hx
    simp at hx
    rw [Array.getElem?_push, ite_eq_left (show sc.length = Γ.size from h.1)] at hu
    cases hu
    exact hs x hx

/-- **A related operand passes `opTyOk`**, given the scope typing and LLVM2Lean's operand check. -/
theorem opTyOk_of_opdRel {m : LLVM2Lean.IR.Module} {env : List (raw_id × dtyp)}
    {sc : Equiv.Corr.Scope} {Γ : LLVM2Lean.IR.Ctx} (hS : ScopeTy env sc Γ)
    {dt : dtyp} {e : exp dtyp} {o : LLVM2Lean.IR.Opd} {t : LLVM2Lean.IR.Ty}
    (hO : OpdRel m sc dt e o) (ht : Equiv.Bridge.TyRel dt t)
    (hc : LLVM2Lean.IR.Opd.check m Γ o t = .ok ()) : opTyOk env (dt, e) = true := by
  cases hO with
  | loc hx =>
    rename_i x lvl
    cases hΓ : Γ[lvl]? with
    | none => simp [LLVM2Lean.IR.Opd.check, hΓ] at hc
    | some t' =>
      have htt : t' = t := by
        simp only [LLVM2Lean.IR.Opd.check, hΓ] at hc
        have hc' : t' = t ∧ t.sized = true := by simpa [LLVM2Lean.IR.req] using hc
        exact hc'.1
      subst htt
      obtain ⟨dt', he, ht'⟩ := hS.2 lvl x t' hx hΓ
      obtain rfl := Equiv.Sim.Instr.TyRel.inj ht' ht
      simp [opTyOk, he, dtEq_refl]
  | const hK => exact opTyOk_of_constRel env hK

/-! ## Instructions -/

section Instrs
open LLVM2Lean.IR (Module Ctx Inst Opd)
open Equiv.Corr (ExpInstRel InstRel ArgsRel GepIdxsRel MaskRel MaskLane MaskLanes CallRel CallTyRel)
open Equiv.Bridge (TyRel)

theorem tyRel_fp_of_arith {v : floating_point_variant} {f : LLVM2Lean.IR.FTy}
    (h : Equiv.Corr.fpArith? v = some f) : TyRel (DTYPE_Base (DTYPE_FP v)) (.fp f) := by
  cases v <;> simp [Equiv.Corr.fpArith?] at h <;> subst h <;> exact .fp _ _ rfl

/-- A `shufflevector` mask passes `opTyOk`. -/
theorem opTyOk_of_maskRel (env : List (raw_id × dtyp)) {dm : dtyp} {em : exp dtyp}
    {mask : List (Option Nat)} (h : MaskRel dm em mask) : opTyOk env (dm, em) = true := by
  cases h with
  | vector _ hl =>
    have key : ∀ {es : List (dtyp × exp dtyp)} {ks}, MaskLanes es ks →
        es.all (fun f => dtEq f.1 (DTYPE_Base (DTYPE_I 32))) = true ∧ opTyOkL env es = true := by
      intro es ks h
      induction h with
      | nil => simp [opTyOkL]
      | cons hx _ ih =>
        simp only [List.all_cons, opTyOkL, Bool.and_eq_true]
        cases hx <;> exact ⟨⟨by simp [dtEq_refl], ih.1⟩, by simp [opTyOk], ih.2⟩
    simp [opTyOk, key hl]
  | zero | undef | poison => simp [opTyOk]
  | splat => simp [opTyOk]

/-- **The operands of a related instruction pass `opTyOk`**, and a `select`'s arms have one type,
given the scope typing and LLVM2Lean's instruction check. -/
theorem instrOk_of_instRel {m : Module} {env : List (raw_id × dtyp)} {sc : Equiv.Corr.Scope}
    {Γ : Ctx} (hS : ScopeTy env sc Γ) {id : instr_id} {ins : instr dtyp}
    {md : List (metadata dtyp)} {i : Inst} (hI : InstRel m sc id ins md i)
    (hwf : Inst.wf m Γ i = .ok ()) :
    (instrOperands ins).all (opTyOk env) = true ∧ selectOk ins = true := by
  have hall := (Equiv.Sim.Instr.Inst.wf_ok hwf).1
  have ok : ∀ {dt e o t}, Equiv.Corr.OpdRel m sc dt e o → TyRel dt t → (o, t) ∈ i.opdTys →
      opTyOk env (dt, e) = true := fun hO ht hm => opTyOk_of_opdRel hS hO ht (hall _ hm)
  cases hI with
  | op hE =>
    cases hE with
    | bin h1 h2 =>
      refine ⟨?_, rfl⟩
      simp only [instrOperands, opOperands, List.all_cons, List.all_nil, Bool.and_true,
        Bool.and_eq_true]
      exact ⟨ok h1 (.int _) (by simp [Inst.opdTys]), ok h2 (.int _) (by simp [Inst.opdTys])⟩
    | vbin h1 h2 =>
      refine ⟨?_, rfl⟩
      simp only [instrOperands, opOperands, List.all_cons, List.all_nil, Bool.and_true,
        Bool.and_eq_true]
      exact ⟨ok h1 (.vec _ _ _ (.int _)) (by simp [Inst.opdTys]),
        ok h2 (.vec _ _ _ (.int _)) (by simp [Inst.opdTys])⟩
    | icmp ht h1 h2 =>
      refine ⟨?_, rfl⟩
      simp only [instrOperands, opOperands, List.all_cons, List.all_nil, Bool.and_true,
        Bool.and_eq_true]
      exact ⟨ok h1 ht (by simp [Inst.opdTys]), ok h2 ht (by simp [Inst.opdTys])⟩
    | cast _ hs _ h1 =>
      refine ⟨?_, rfl⟩
      simp only [instrOperands, opOperands, List.all_cons, List.all_nil, Bool.and_true]
      exact ok h1 hs (by simp [Inst.opdTys])
    | bitcastF _ hs _ h1 =>
      refine ⟨?_, rfl⟩
      simp only [instrOperands, opOperands, List.all_cons, List.all_nil, Bool.and_true]
      exact ok h1 hs (by simp [Inst.opdTys])
    | select hc ht h0 h1 h2 =>
      refine ⟨?_, by simp [selectOk, dtEq_refl]⟩
      simp only [instrOperands, opOperands, List.all_cons, List.all_nil, Bool.and_true,
        Bool.and_eq_true]
      exact ⟨ok h0 hc (by simp [Inst.opdTys]), ok h1 ht (by simp [Inst.opdTys]),
        ok h2 ht (by simp [Inst.opdTys])⟩
    | freeze ht h1 =>
      refine ⟨?_, rfl⟩
      simp only [instrOperands, opOperands, List.all_cons, List.all_nil, Bool.and_true]
      exact ok h1 ht (by simp [Inst.opdTys])
    | extractValue ht h1 _ =>
      refine ⟨?_, rfl⟩
      simp only [instrOperands, opOperands, List.all_cons, List.all_nil, Bool.and_true]
      exact ok h1 ht (by simp [Inst.opdTys])
    | insertValue ht het h1 h2 _ =>
      refine ⟨?_, rfl⟩
      simp only [instrOperands, opOperands, List.all_cons, List.all_nil, Bool.and_true,
        Bool.and_eq_true]
      exact ⟨ok h1 ht (by simp [Inst.opdTys]), ok h2 het (by simp [Inst.opdTys])⟩
    | extractElement ht h1 h2 =>
      refine ⟨?_, rfl⟩
      simp only [instrOperands, opOperands, List.all_cons, List.all_nil, Bool.and_true,
        Bool.and_eq_true]
      exact ⟨ok h1 ht (by simp [Inst.opdTys]), ok h2 (.int _) (by simp [Inst.opdTys])⟩
    | insertElement ht het h1 h2 h3 =>
      refine ⟨?_, rfl⟩
      simp only [instrOperands, opOperands, List.all_cons, List.all_nil, Bool.and_true,
        Bool.and_eq_true]
      exact ⟨ok h1 ht (by simp [Inst.opdTys]),
        ok h2 het (by simp [Inst.opdTys, LLVM2Lean.IR.Ty.vecElt]),
        ok h3 (.int _) (by simp [Inst.opdTys])⟩
    | shuffleVector ht h1 h2 hm =>
      refine ⟨?_, rfl⟩
      simp only [instrOperands, opOperands, List.all_cons, List.all_nil, Bool.and_true,
        Bool.and_eq_true]
      exact ⟨ok h1 ht (by simp [Inst.opdTys]), ok h2 ht (by simp [Inst.opdTys]),
        opTyOk_of_maskRel env hm⟩
    | gep _ hb hx =>
      refine ⟨?_, rfl⟩
      simp only [instrOperands, opOperands, List.all_cons, Bool.and_eq_true]
      refine ⟨ok hb .ptr (by simp [Inst.opdTys]), ?_⟩
      rename_i is _
      have : ∀ {xs : List (dtyp × exp dtyp)} {os : List (Nat × Opd)}, GepIdxsRel m sc xs os →
          (∀ p ∈ os, Opd.check m Γ p.2 (.int p.1) = .ok ()) → xs.all (opTyOk env) = true := by
        intro xs os h hm
        induction h with
        | nil => rfl
        | cons ho _ ih =>
          simp only [List.all_cons, Bool.and_eq_true]
          exact ⟨opTyOk_of_opdRel hS ho (.int _) (hm (_, _) List.mem_cons_self),
            ih fun p hp => hm p (by simp [hp])⟩
      exact this hx fun p hp => hall _ (by
        simp only [Inst.opdTys, List.mem_cons, List.mem_map]
        exact .inr ⟨p, hp, rfl⟩)
    | fbin _ hf _ _ h1 h2 =>
      refine ⟨?_, rfl⟩
      simp only [instrOperands, opOperands, List.all_cons, List.all_nil, Bool.and_true,
        Bool.and_eq_true]
      exact ⟨ok h1 (tyRel_fp_of_arith hf) (by simp [Inst.opdTys]),
        ok h2 (tyRel_fp_of_arith hf) (by simp [Inst.opdTys])⟩
    | fneg hf _ h1 =>
      refine ⟨?_, rfl⟩
      simp only [instrOperands, opOperands, List.all_cons, List.all_nil, Bool.and_true]
      exact ok h1 (tyRel_fp_of_arith hf) (by simp [Inst.opdTys])
    | fcmp hf _ h1 h2 =>
      refine ⟨?_, rfl⟩
      simp only [instrOperands, opOperands, List.all_cons, List.all_nil, Bool.and_true,
        Bool.and_eq_true]
      exact ⟨ok h1 (tyRel_fp_of_arith hf) (by simp [Inst.opdTys]),
        ok h2 (tyRel_fp_of_arith hf) (by simp [Inst.opdTys])⟩
    | fpext _ h1 =>
      refine ⟨?_, rfl⟩
      simp only [instrOperands, opOperands, List.all_cons, List.all_nil, Bool.and_true]
      exact ok h1 (.fp _ _ rfl) (by simp [Inst.opdTys])
    | fptrunc _ _ h1 =>
      refine ⟨?_, rfl⟩
      simp only [instrOperands, opOperands, List.all_cons, List.all_nil, Bool.and_true]
      exact ok h1 (.fp _ _ rfl) (by simp [Inst.opdTys])
    | fptoi _ hf h1 =>
      refine ⟨?_, rfl⟩
      simp only [instrOperands, opOperands, List.all_cons, List.all_nil, Bool.and_true]
      exact ok h1 (tyRel_fp_of_arith hf) (by simp [Inst.opdTys])
    | itofp _ _ h1 =>
      refine ⟨?_, rfl⟩
      simp only [instrOperands, opOperands, List.all_cons, List.all_nil, Bool.and_true]
      exact ok h1 (.int _) (by simp [Inst.opdTys])
  | call hC =>
    refine ⟨?_, rfl⟩
    obtain ⟨s, -, -, -, -, hA, -⟩ := hC
    rename_i c
    have : ∀ {cps} {xs : List ((dtyp × exp dtyp) × List param_attr)} {as : List LLVM2Lean.IR.Arg},
        ArgsRel m sc cps xs as → (∀ a ∈ as, Opd.check m Γ a.val a.ty = .ok ()) →
        (xs.map Prod.fst).all (opTyOk env) = true := by
      intro cps xs as h hm
      induction h with
      | nil => rfl
      | cons _ _ ht hO _ ih =>
        simp only [List.map_cons, List.all_cons, Bool.and_eq_true]
        exact ⟨opTyOk_of_opdRel hS hO ht (hm _ (by simp)), ih fun a ha => hm a (by simp [ha])⟩
    exact this hA fun a ha => hall _ (by
      simp only [Inst.opdTys, LLVM2Lean.IR.Call.opdTys, List.mem_append, List.mem_map]
      exact .inr ⟨a, ha, rfl⟩)
  | alloca => exact ⟨rfl, rfl⟩
  | load _ _ hp =>
    refine ⟨?_, rfl⟩
    simp only [instrOperands, List.all_cons, List.all_nil, Bool.and_true]
    exact ok hp .ptr (by simp [Inst.opdTys])
  | store ht _ hv hp =>
    refine ⟨?_, rfl⟩
    simp only [instrOperands, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
    exact ⟨ok hv ht (by simp [Inst.opdTys]), ok hp .ptr (by simp [Inst.opdTys])⟩

/-- `pathTy` (Vellvm, `extractvalue`'s path) and `Ty.path?` agree along `TyRel`. -/
theorem pathTy_of_tyPath : ∀ (idxs : List int_syntax) (is : List Nat) {dt : dtyp}
    {t t' : LLVM2Lean.IR.Ty}, TyRel dt t → idxs.map Equiv.Corr.litInt = is.map Int.ofNat →
    t.path? is = some t' → ∃ dt', pathTy dt idxs = some dt' ∧ TyRel dt' t'
  | [], [], dt, t, t', ht, _, h => by
    simp only [LLVM2Lean.IR.Ty.path?, Option.some.injEq] at h; subst h
    exact ⟨dt, by simp [pathTy], ht⟩
  | [], _ :: _, _, _, _, _, h, _ | _ :: _, [], _, _, _, _, h, _ => by simp at h
  | i :: idxs, k :: is, dt, t, t', ht, hi, h => by
    simp only [List.map_cons, List.cons.injEq] at hi
    obtain ⟨hk, hi⟩ := hi
    simp only [LLVM2Lean.IR.Ty.path?] at h
    cases ht with
    | struct p dts ts hs =>
      simp only [LLVM2Lean.IR.Ty.field?] at h
      cases hf : ts[k]? with
      | none => simp [hf] at h
      | some u =>
        rw [hf] at h
        obtain ⟨du, hdu, hru⟩ := Equiv.Sim.InstrF2.tyRelList_get? hs k u hf
        obtain ⟨dt', h1, h2⟩ := pathTy_of_tyPath idxs is hru hi h
        refine ⟨dt', ?_, h2⟩
        simp only [pathTy, hk]
        rw [show (Int.ofNat k).toNat = k from rfl, hdu]
        exact h1
    | arr n du u hu =>
      simp only [LLVM2Lean.IR.Ty.field?] at h
      split at h
      · obtain ⟨dt', h1, h2⟩ := pathTy_of_tyPath idxs is hu hi (by simpa using h)
        exact ⟨dt', by simp [pathTy, h1], h2⟩
      · simp at h
    | vec n du u hu => simp [LLVM2Lean.IR.Ty.field?] at h
    | int | byte | ptr | void | fp => simp [LLVM2Lean.IR.Ty.field?] at h

theorem maskRel_length {dm : dtyp} {em : exp dtyp} {mask : List (Option Nat)}
    (h : MaskRel dm em mask) : ∃ n, dm = DTYPE_Array true n (DTYPE_Base (DTYPE_I 32)) ∧
      n.toNat = mask.length := by
  cases h with
  | vector hn hl =>
    refine ⟨_, rfl, ?_⟩
    rw [hn]
    clear hn
    induction hl with
    | nil => rfl
    | cons _ _ ih => simp [ih]
  | zero | undef | poison | splat => exact ⟨_, rfl, by simp⟩

/-- **A related defining instruction defines a value of a related type**: Vellvm's `defTyI` and
LLVM2Lean's `Inst.resultTy`, given the instruction's shape check and a non-variadic call. -/
theorem defTy_of_instRel {m : Module} {sc : Equiv.Corr.Scope} {x : raw_id} {ins : instr dtyp}
    {md : List (metadata dtyp)} {i : Inst} (hI : InstRel m sc (IId x) ins md i)
    (hsh : i.shapeOk m = .ok ()) (hva : ∀ c, i = .call c → c.fty.varargs = false) :
    ∃ dt, defTyI ins = some dt ∧ TyRel dt i.resultTy := by
  cases hI with
  | op hE =>
    cases hE with
    | bin => exact ⟨_, rfl, .int _⟩
    | vbin => exact ⟨_, rfl, .vec _ _ _ (.int _)⟩
    | icmp ht =>
      refine ⟨_, rfl, ?_⟩
      cases ht with
      | vec n du u _ => exact .vec _ _ _ (.int 1)
      | int | byte | ptr | void | fp | struct | arr => exact .int 1
    | cast _ _ ht => exact ⟨_, rfl, ht⟩
    | bitcastF _ _ ht => exact ⟨_, rfl, ht⟩
    | select _ ht => exact ⟨_, rfl, ht⟩
    | freeze ht => exact ⟨_, rfl, ht⟩
    | @extractValue dt e idxs t a is ht _ hi =>
      have hp : (t.path? is).isSome = true := by
        simp only [LLVM2Lean.IR.Inst.shapeOk, LLVM2Lean.IR.req] at hsh
        split at hsh
        · simp_all
        · cases hsh
      obtain ⟨t', ht'⟩ := Option.isSome_iff_exists.1 hp
      obtain ⟨dt', h1, h2⟩ := pathTy_of_tyPath idxs is ht hi ht'
      refine ⟨dt', by simp [defTyI, opTy, h1], ?_⟩
      simp [Inst.resultTy, ht', h2]
    | insertValue ht => exact ⟨_, rfl, ht⟩
    | extractElement ht =>
      cases ht with
      | vec n du u hu => exact ⟨du, rfl, hu⟩
      | int | byte | ptr | void | fp | struct | arr =>
        simp [LLVM2Lean.IR.Inst.shapeOk, LLVM2Lean.IR.req, LLVM2Lean.IR.Ty.isVec] at hsh <;>
          cases hsh
    | insertElement ht => exact ⟨_, rfl, ht⟩
    | shuffleVector ht _ _ hm =>
      obtain ⟨n, rfl, hn⟩ := maskRel_length hm
      cases ht with
      | vec k du u hu =>
        refine ⟨_, rfl, ?_⟩
        simp only [Inst.resultTy, LLVM2Lean.IR.Ty.vecElt, ← hn]
        exact .vec _ _ _ hu
      | int | byte | ptr | void | fp | struct | arr =>
        simp [LLVM2Lean.IR.Inst.shapeOk, LLVM2Lean.IR.fail] at hsh <;> cases hsh
    | gep => exact ⟨_, rfl, .ptr⟩
    | fbin _ hf => exact ⟨_, rfl, tyRel_fp_of_arith hf⟩
    | fneg hf => exact ⟨_, rfl, tyRel_fp_of_arith hf⟩
    | fcmp => exact ⟨_, rfl, .int 1⟩
    | fpext => exact ⟨_, rfl, .fp _ _ rfl⟩
    | fptrunc => exact ⟨_, rfl, .fp _ _ rfl⟩
    | fptoi => exact ⟨_, rfl, .int _⟩
    | itofp _ hf => exact ⟨_, rfl, tyRel_fp_of_arith hf⟩
  | @call _ dt f args anns obs _ c hC =>
    obtain ⟨s, -, -, -, hT, -⟩ := hC
    have hv := hva c rfl
    simp only [CallTyRel, hv] at hT
    exact ⟨dt, rfl, hT.1⟩
  | alloca => exact ⟨_, rfl, .ptr⟩
  | load ht => exact ⟨_, rfl, ht⟩

end Instrs

/-! ## Straight-line code -/

section Code
open LLVM2Lean.IR (Module Ctx Inst Opd)
open Equiv.Corr (CodeRel codeSlots slotOf)
open Equiv.Bridge (TyRel)

/-- **Related straight-line code passes `defTyOk`'s instruction checks and keeps the scope typing**:
given LLVM2Lean's check of the instructions, `env`'s types for the defined locals (`defTyI`), and
non-variadic calls. -/
theorem code_ok {m : Module} {env : List (raw_id × dtyp)} :
    ∀ {sc : Equiv.Corr.Scope} {Γ : Ctx} {k : Nat} {code : Equiv.Corr.VCode} {insts : List Inst},
      ScopeTy env sc Γ → CodeRel m sc code insts → Inst.wfList m Γ k insts = .ok () →
      (∀ x ins md dt, ((instr_id.IId x, ins), md) ∈ code → defTyI ins = some dt → envTy env x = some dt) →
      (∀ c, Inst.call c ∈ insts → c.fty.varargs = false) →
      (∀ e ∈ code, (instrOperands e.1.2).all (opTyOk env) = true ∧ selectOk e.1.2 = true) ∧
        ScopeTy env (sc ++ codeSlots code) (Γ ++ (insts.map Inst.resultTy).toArray) := by
  intro sc Γ k code insts hS hC hw hE hva
  induction hC generalizing Γ k with
  | nil => exact ⟨by simp, by simpa [codeSlots] using hS⟩
  | @cons sc id ins md rest i is hI _ _ ih =>
    obtain ⟨hw1, hw2⟩ := Equiv.Sim.Instr.wfList_cons hw
    have h0 := instrOk_of_instRel hS hI hw1
    have hS' : ScopeTy env (sc ++ [slotOf id]) (Γ.push i.resultTy) := by
      refine hS.push _ _ fun x hx => ?_
      cases id with
      | IVoid _ => cases hx
      | IId y =>
        cases hx
        obtain ⟨dt, hd, ht⟩ := defTy_of_instRel hI (Equiv.Sim.Instr.Inst.wf_ok hw1).2
          (fun c hc => hva c (by simp [hc]))
        exact ⟨dt, hE x ins md dt (List.mem_cons_self ..) hd, ht⟩
    obtain ⟨ih1, ih2⟩ := ih hS' hw2 (fun x ins' md' dt' hm => hE x ins' md' dt' (by simp [hm]))
      (fun c hc => hva c (by simp [hc]))
    refine ⟨?_, ?_⟩
    · intro e he
      simp only [List.mem_cons] at he
      rcases he with rfl | he
      · exact h0
      · exact ih1 e he
    · have e1 : sc ++ codeSlots (((id, ins), md) :: rest) = sc ++ [slotOf id] ++ codeSlots rest := by
        simp [codeSlots]
      have e2 : Γ ++ ((i :: is).map Inst.resultTy).toArray =
          Γ.push i.resultTy ++ (is.map Inst.resultTy).toArray := by
        rw [Array.push_eq_append, Array.append_assoc]; simp
      rw [e1, e2]; exact ih2

end Code

/-! ## Terminators -/

section Term
open LLVM2Lean.IR (Module Ctx Inst Opd Term)
open Equiv.Corr (TermRel)
open Equiv.Bridge (TyRel)

/-- **The operands of a related terminator pass `opTyOk`**, given the scope typing and LLVM2Lean's
terminator operand check (`Term.opdTys` at the return type `ret`). -/
theorem termOk_of_termRel {m : Module} {env : List (raw_id × dtyp)} {sc : Equiv.Corr.Scope}
    {Γ : Ctx} (hS : ScopeTy env sc Γ) {bs : List Equiv.Corr.VBlock} {w : Equiv.Corr.FnWit}
    {src : block_id} {ret : LLVM2Lean.IR.Ty} {vt : terminator dtyp} {t : Term}
    (hT : TermRel m bs w sc src ret vt t)
    (hc : ∀ p ∈ t.opdTys ret, Opd.HasTy m Γ p.1 p.2) :
    (termOperands vt).all (opTyOk env) = true := by
  have ok : ∀ {dt e o u}, Equiv.Corr.OpdRel m sc dt e o → TyRel dt u → (o, u) ∈ t.opdTys ret →
      opTyOk env (dt, e) = true := fun hO ht hm =>
    opTyOk_of_opdRel hS hO ht (LLVM2Lean.IR.Opd.check_eq_ok.2 (hc _ hm))
  cases hT with
  | ret ht hO => simpa [termOperands] using ok hO ht (by simp [Term.opdTys])
  | retVoid => rfl
  | condBr hO => simpa [termOperands] using ok hO (.int 1) (by simp [Term.opdTys])
  | br => rfl
  | switch hO => simpa [termOperands] using ok hO (.int _) (by simp [Term.opdTys])
  | unreachable => rfl

/-- **A related `ret` returns a value of a type related to the return type.** -/
theorem retTy_of_termRel {m : Module} {sc : Equiv.Corr.Scope} {bs : List Equiv.Corr.VBlock}
    {w : Equiv.Corr.FnWit} {src : block_id} {ret : LLVM2Lean.IR.Ty} {vt : terminator dtyp}
    {t : Term} (hT : TermRel m bs w sc src ret vt t) :
    ∀ u e, vt = .TERM_Ret (u, e) → TyRel u ret := by
  intro u e he
  cases hT <;> cases he
  assumption

end Term

/-! ## φ-nodes at an edge -/

section Phi
open LLVM2Lean.IR (Module Ctx Opd)
open Equiv.Corr (PhiArgsRel PhiParamsRel)
open Equiv.Bridge (TyRel)

/-- **The φ entries for an edge's source pass `opTyOk`**: the jump's arguments (`PhiArgsRel`) are
typed in the source's context at the target's parameter types, which are related to the φ types
(`PhiParamsRel`). -/
theorem phiOk_of_phiArgsRel {m : Module} {env : List (raw_id × dtyp)} {sc : Equiv.Corr.Scope}
    {Γ : Ctx} (hS : ScopeTy env sc Γ) {src : block_id} :
    ∀ {phis : Equiv.Corr.VPhis} {os : List Opd} {ts : List LLVM2Lean.IR.Ty},
      PhiArgsRel m sc src phis os → PhiParamsRel phis ts →
      (∀ p ∈ os.zip ts, Opd.HasTy m Γ p.1 p.2) →
      ∀ x fm dt ins md, ((x, Phi fm dt ins), md) ∈ phis → ∀ e, (src, e) ∈ ins →
        opTyOk env (dt, e) = true := by
  intro phis os ts hA hP hT
  induction hA generalizing ts with
  | nil => intro _ _ _ _ _ h; cases h
  | @cons x fm dt ins md e o rest os _ _ hall _ ih =>
    cases hP with
    | @cons _ _ _ _ t _ ts' ht hP' =>
      intro x' fm' dt' ins' md' hm e' he'
      simp only [List.mem_cons] at hm
      rcases hm with hm | hm
      · cases hm
        exact opTyOk_of_opdRel hS (hall e' he') ht
          (LLVM2Lean.IR.Opd.check_eq_ok.2 (hT (o, t) (by simp)))
      · exact ih hP' (fun p hp => hT p (by simp [hp])) x' fm' dt' ins' md' hm e' he'

end Phi

/-! ## Scopes along the dominator tree -/

section Blocks
open LLVM2Lean.IR (Module Ctx Inst Opd Func Block Label)
open Equiv.Corr (FuncRel FnWit PhiParamsRel phiIds codeSlots CodeRel)
open Equiv.Bridge (TyRel)
open Equiv.Whole.Scope (vblockOf)

/-- The scope typing extends over a block's φ-nodes, at their parameter types. -/
theorem ScopeTy.phis {env : List (raw_id × dtyp)} :
    ∀ {phis : Equiv.Corr.VPhis} {ts : List LLVM2Lean.IR.Ty} {sc : Equiv.Corr.Scope} {Γ : Ctx},
      ScopeTy env sc Γ → PhiParamsRel phis ts →
      (∀ x fm dt ins md, ((x, Phi fm dt ins), md) ∈ phis → envTy env x = some dt) →
      ScopeTy env (sc ++ (phiIds phis).map some) (Γ ++ ts.toArray) := by
  intro phis ts sc Γ hS hP hE
  induction hP generalizing sc Γ with
  | nil => simpa [phiIds] using hS
  | @cons x dt ins md t rest ts ht _ ih =>
    have hS' := hS.push (some x) t fun y hy => by
      cases hy; exact ⟨dt, hE x [] dt ins md (List.mem_cons_self ..), ht⟩
    have := ih hS' fun y fm dt' ins' md' hm => hE y fm dt' ins' md' (List.mem_cons_of_mem _ hm)
    have e1 : sc ++ (phiIds (((x, Phi [] dt ins), md) :: rest)).map some =
        sc ++ [some x] ++ (phiIds rest).map some := by simp [phiIds]
    have e2 : Γ ++ (t :: ts).toArray = Γ.push t ++ ts.toArray := by
      rw [Array.push_eq_append, Array.append_assoc]; simp
    rw [e1, e2]; exact this

/-- **The scope of every block's terminator is typed by `env` against `fn.endCtx`**, given `env`'s
types for the arguments (at the function's parameter types), the φ-nodes and the defining
instructions, and non-variadic calls. -/
theorem scopeTy_end {m : Module} {w : FnWit} {d : Equiv.Corr.VDef} {fn : Func}
    (hR : FuncRel m w d fn) (hW : Func.wf m fn = .ok ()) {env : List (raw_id × dtyp)}
    (hA : ScopeTy env (d.df_args.map some) fn.ty.params.toArray)
    (hP : ∀ l vb, vblockOf w d l = some vb →
      ∀ x fm dt ins md, ((x, Phi fm dt ins), md) ∈ vb.blk_phis → envTy env x = some dt)
    (hD : ∀ l vb, vblockOf w d l = some vb →
      ∀ x ins md dt, ((instr_id.IId x, ins), md) ∈ vb.blk_code → defTyI ins = some dt →
        envTy env x = some dt)
    (hva : ∀ (l : Label) (b : Block) c, fn.blocks[l]? = some b → Inst.call c ∈ b.insts →
      c.fty.varargs = false)
    (l : Label) : ∀ sc, w.scopes[l]? = some sc → ScopeTy env sc (fn.endCtx l) := by
  induction l using Nat.strongRecOn with
  | ind l ih =>
  intro sc hs
  obtain ⟨b, hb⟩ := Equiv.Whole.Scope.block_of_scope hR hs
  obtain ⟨vb, hvb, sc0, hif, -, -, hC, hsc, -⟩ := Equiv.Whole.Scope.blockRel_at hR hb
  rw [hs] at hsc; cases hsc
  have hF := LLVM2Lean.IR.Block.wf_facts (LLVM2Lean.IR.Func.wf_block hW hb)
  have hend : fn.endCtx l = fn.inCtx l ++ b.params.toArray ++ (b.insts.map Inst.resultTy).toArray := by
    rw [Func.endCtx_eq, hb]; simp [Block.localTys, Array.append_assoc]
  have h0 : ScopeTy env sc0 (fn.inCtx l ++ b.params.toArray) := by
    obtain ⟨-, hc0, -⟩ := Equiv.Whole.Scope.cert hW hb
    split at hif
    · rename_i hl0
      subst hl0
      obtain ⟨hid, -, -, -, rfl⟩ := hif
      rw [Equiv.Whole.Scope.inCtx_of_none hb hid, (hc0 rfl).2.2]
      simpa using hA
    · obtain ⟨p, dsc, hp, hpl, hd, hpp, rfl⟩ := hif
      rw [(Equiv.Whole.Scope.take_inherit hR hW hb hp hd).2,
        Equiv.Whole.Scope.inCtx_of_idom hb hp hpl]
      exact (ih p hpl dsc hd).phis hpp (hP l vb hvb)
  rw [hend]
  exact (code_ok h0 hC hF.insts (hD l vb hvb) (fun c hc => hva l b c hb hc)).2

/-- **The block of every label passes `defTyOk`'s code and terminator checks**, under the premises
of `scopeTy_end`. -/
theorem block_ok {m : Module} {w : FnWit} {d : Equiv.Corr.VDef} {fn : Func}
    (hR : FuncRel m w d fn) (hW : Func.wf m fn = .ok ()) {env : List (raw_id × dtyp)}
    (hA : ScopeTy env (d.df_args.map some) fn.ty.params.toArray)
    (hP : ∀ l vb, vblockOf w d l = some vb →
      ∀ x fm dt ins md, ((x, Phi fm dt ins), md) ∈ vb.blk_phis → envTy env x = some dt)
    (hD : ∀ l vb, vblockOf w d l = some vb →
      ∀ x ins md dt, ((instr_id.IId x, ins), md) ∈ vb.blk_code → defTyI ins = some dt →
        envTy env x = some dt)
    (hva : ∀ (l : Label) (b : Block) c, fn.blocks[l]? = some b → Inst.call c ∈ b.insts →
      c.fty.varargs = false)
    {l : Label} {b : Block} (hb : fn.blocks[l]? = some b) {vb : Equiv.Corr.VBlock}
    (hvb : vblockOf w d l = some vb) :
    vb.blk_code.all (fun ((_, i), _) => (instrOperands i).all (opTyOk env) && selectOk i) = true ∧
      (termOperands vb.blk_term.1.2).all (opTyOk env) = true := by
  obtain ⟨vb', hvb', sc0, hif, -, -, hC, hsc, hT⟩ := Equiv.Whole.Scope.blockRel_at hR hb
  rw [hvb] at hvb'; cases hvb'
  have hF := LLVM2Lean.IR.Block.wf_facts (LLVM2Lean.IR.Func.wf_block hW hb)
  have h0 : ScopeTy env sc0 (fn.inCtx l ++ b.params.toArray) := by
    obtain ⟨-, hc0, -⟩ := Equiv.Whole.Scope.cert hW hb
    split at hif
    · rename_i hl0
      subst hl0
      obtain ⟨hid, -, -, -, rfl⟩ := hif
      rw [Equiv.Whole.Scope.inCtx_of_none hb hid, (hc0 rfl).2.2]
      simpa using hA
    · obtain ⟨p, dsc, hp, hpl, hd, hpp, rfl⟩ := hif
      rw [(Equiv.Whole.Scope.take_inherit hR hW hb hp hd).2,
        Equiv.Whole.Scope.inCtx_of_idom hb hp hpl]
      exact (scopeTy_end hR hW hA hP hD hva p dsc hd).phis hpp (hP l vb hvb)
  obtain ⟨hc, hS⟩ := code_ok h0 hC hF.insts (hD l vb hvb) (fun c hc => hva l b c hb hc)
  refine ⟨List.all_eq_true.2 fun e he => by simpa using hc e he, ?_⟩
  have hend : fn.endCtx l = fn.inCtx l ++ b.params.toArray ++ (b.insts.map Inst.resultTy).toArray := by
    rw [Func.endCtx_eq, hb]; simp [Block.localTys, Array.append_assoc]
  have htc := hF.term
  simp only [LLVM2Lean.IR.Term.wf, LLVM2Lean.IR.Check.bind_eq_ok,
    LLVM2Lean.IR.Opd.checkAll_eq_ok] at htc
  rw [hend] at htc
  exact termOk_of_termRel hS hT htc.1

end Blocks

/-! ## The type environment: one entry per local -/

section Env
open Vellvm.Syntax.CFG
open Equiv.Corr (blockDefs phiIds codeSlots)

theorem envTy_of_mem {env : List (raw_id × dtyp)} (hN : (env.map Prod.fst).Nodup) {x : raw_id}
    {t : dtyp} (hm : (x, t) ∈ env) : envTy env x = some t := by
  induction env with
  | nil => cases hm
  | cons e env ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hN
    simp only [envTy, List.find?_cons]
    rcases List.mem_cons.1 hm with rfl | hm
    · simp
    · have hne : (e.1 == x) = false := by
        rw [beq_eq_false_iff_ne]; rintro rfl; exact hN.1 ⟨_, hm, rfl⟩
      simp only [hne]; exact ih hN.2 hm

theorem zip_fst_sublist {α β : Type} : ∀ (a : List α) (b : List β), ((a.zip b).map Prod.fst).Sublist a
  | [], _ => by simp
  | _ :: _, [] => by simp
  | x :: a, _ :: b => by simpa using (zip_fst_sublist a b).cons_cons x

theorem flatMap_sublist {α β : Type} {f g : α → List β} (h : ∀ x, (f x).Sublist (g x)) :
    ∀ l : List α, (l.flatMap f).Sublist (l.flatMap g)
  | [] => by simp
  | x :: l => by simpa using (h x).append (flatMap_sublist h l)

/-- The keys of `tyEnv q d` are among `d`'s arguments and block definitions, in order. -/
theorem tyEnv_keys (q : mcfg dtyp) (d : definition dtyp (cfg dtyp)) :
    ((tyEnv q d).map Prod.fst).Sublist (df_args d ++ (blks (df_instrs d)).flatMap blockDefs) := by
  simp only [tyEnv, List.map_append, List.map_flatMap]
  refine List.Sublist.append (zip_fst_sublist _ _) (flatMap_sublist (fun b => ?_) _)
  simp only [blockDefs]
  refine List.Sublist.append (by simp only [phiIds, List.map_map]; exact List.Sublist.refl _) ?_
  induction b.blk_code with
  | nil => simp [codeSlots]
  | cons e code ih =>
    obtain ⟨⟨id, i⟩, md⟩ := e
    cases id with
    | IVoid n => simpa [codeSlots, Equiv.Corr.slotOf] using ih
    | IId x =>
      cases hd : defTyI i with
      | none => simpa [codeSlots, Equiv.Corr.slotOf, hd] using ih.cons x
      | some t => simpa [codeSlots, Equiv.Corr.slotOf, hd] using ih.cons_cons x

/-- **`tyEnv` has one entry per local**, by `FuncRel`'s SSA clause. -/
theorem tyEnv_nodup {q : mcfg dtyp} {d : definition dtyp (cfg dtyp)}
    (hN : (df_args d ++ (blks (df_instrs d)).flatMap blockDefs).Nodup) :
    ((tyEnv q d).map Prod.fst).Nodup :=
  (tyEnv_keys q d).nodup hN

theorem envTy_phi {q : mcfg dtyp} {d : definition dtyp (cfg dtyp)}
    (hN : (df_args d ++ (blks (df_instrs d)).flatMap blockDefs).Nodup) {vb : block dtyp}
    (hvb : vb ∈ blks (df_instrs d)) {x fm dt ins md} (hm : ((x, Phi fm dt ins), md) ∈ vb.blk_phis) :
    envTy (tyEnv q d) x = some dt := by
  refine envTy_of_mem (tyEnv_nodup hN) ?_
  simp only [tyEnv, List.mem_append, List.mem_flatMap]
  exact .inr ⟨vb, hvb, .inl (List.mem_map.2 ⟨_, hm, rfl⟩)⟩

theorem envTy_code {q : mcfg dtyp} {d : definition dtyp (cfg dtyp)}
    (hN : (df_args d ++ (blks (df_instrs d)).flatMap blockDefs).Nodup) {vb : block dtyp}
    (hvb : vb ∈ blks (df_instrs d)) {x ins md dt} (hm : ((instr_id.IId x, ins), md) ∈ vb.blk_code)
    (hd : defTyI ins = some dt) : envTy (tyEnv q d) x = some dt := by
  refine envTy_of_mem (tyEnv_nodup hN) ?_
  simp only [tyEnv, List.mem_append, List.mem_flatMap]
  refine .inr ⟨vb, hvb, .inr (List.mem_filterMap.2 ⟨_, hm, ?_⟩)⟩
  simp [hd]

theorem envTy_arg {q : mcfg dtyp} {d : definition dtyp (cfg dtyp)}
    (hN : (df_args d ++ (blks (df_instrs d)).flatMap blockDefs).Nodup) {x : raw_id} {dt : dtyp}
    (hm : (x, dt) ∈ (df_args d).zip (paramTys q (dc_name (df_prototype d)))) :
    envTy (tyEnv q d) x = some dt :=
  envTy_of_mem (tyEnv_nodup hN) (by simp only [tyEnv, List.mem_append]; exact .inl hm)

/-- **The arguments are typed** when `paramTys` is related to the function's parameter types,
one by one (`TyRelList`). -/
theorem scopeTy_args {q : mcfg dtyp} {d : definition dtyp (cfg dtyp)}
    (hN : (df_args d ++ (blks (df_instrs d)).flatMap blockDefs).Nodup)
    {ps : List LLVM2Lean.IR.Ty} (hlen : (df_args d).length = ps.length)
    (hT : Equiv.Bridge.TyRelList (paramTys q (dc_name (df_prototype d))) ps) :
    ScopeTy (tyEnv q d) ((df_args d).map some) ps.toArray := by
  refine ⟨by simp [hlen], fun lvl x t hx ht => ?_⟩
  simp only [List.getElem?_map, Option.map_eq_some_iff, Option.some.injEq] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  simp only [List.getElem?_toArray] at ht
  obtain ⟨dt, hdt, hr⟩ := Equiv.Sim.InstrF2.tyRelList_get? hT lvl t ht
  refine ⟨dt, envTy_arg hN (List.mem_iff_getElem?.2 ⟨lvl, ?_⟩), hr⟩
  rw [List.getElem?_zip_eq_some]; exact ⟨hy, hdt⟩

end Env

/-! ## One function -/

section Fn
open Vellvm.Syntax.CFG
open LLVM2Lean.IR (Module Func Block Label Inst)
open Equiv.Corr (FuncRel FnWit)
open Equiv.Whole.Scope (vblockOf vblockOf_mem)

/-- **Every labelled block of a related, checked function passes `defTyOk`'s code and terminator
checks at `tyEnv q d`**, when `paramTys` is related to the function's parameter types and its
calls are not variadic. -/
theorem fn_blocks_ok {q : mcfg dtyp} {m : Module} {w : FnWit} {d : Equiv.Corr.VDef} {fn : Func}
    (hR : FuncRel m w d fn) (hW : Func.wf m fn = .ok ())
    (hT : Equiv.Bridge.TyRelList (paramTys q (dc_name (df_prototype d))) fn.ty.params)
    (hva : ∀ (l : Label) (b : Block) c, fn.blocks[l]? = some b → Inst.call c ∈ b.insts →
      c.fty.varargs = false)
    {l : Label} {b : Block} (hb : fn.blocks[l]? = some b) {vb : Equiv.Corr.VBlock}
    (hvb : vblockOf w d l = some vb) :
    vb.blk_code.all (fun ((_, i), _) => (instrOperands i).all (opTyOk (tyEnv q d)) && selectOk i)
        = true ∧
      (termOperands vb.blk_term.1.2).all (opTyOk (tyEnv q d)) = true := by
  have hN := hR.defsNodup
  exact block_ok hR hW (scopeTy_args hN hR.len hT)
    (fun _ _ hv _ _ _ _ _ hm => envTy_phi hN (vblockOf_mem hv).1 hm)
    (fun _ _ hv _ _ _ _ hm hd => envTy_code hN (vblockOf_mem hv).1 hm hd) hva hb hvb

/-- **A related jump types its target's φ entries for the source**: the jump's edge check
(`Edge.wf`, no extra parameters) types its arguments at the target block's parameters, which are
related to the target's φ types (`BlockRel`'s `PhiParamsRel`). -/
theorem jump_phis_ok {m : Module} {w : FnWit} {d : Equiv.Corr.VDef} {fn : Func}
    (hR : FuncRel m w d fn) {env : List (raw_id × dtyp)} {sc : Equiv.Corr.Scope}
    {Γ : LLVM2Lean.IR.Ctx} (hS : ScopeTy env sc Γ) {src tgt : block_id} {j : LLVM2Lean.IR.Jump}
    {l : Label}
    (hJ : Equiv.Corr.JumpRel m d.df_instrs.blks w sc src tgt j)
    (hE : LLVM2Lean.IR.Edge.wf m fn l ⟨Γ, [], false, j⟩ = .ok ())
    {tb : Equiv.Corr.VBlock} (htb : Equiv.Corr.findBlock tgt d.df_instrs.blks = some tb) :
    ∀ x fm dt ins md, ((x, Phi fm dt ins), md) ∈ tb.blk_phis → ∀ e, (src, e) ∈ ins →
      opTyOk env (dt, e) = true := by
  obtain ⟨hpos, hlab, tb', htb', hA⟩ := hJ
  rw [htb] at htb'; cases htb'
  obtain ⟨t, ht, -, hlen, -, hargs, -⟩ := LLVM2Lean.IR.Edge.wf_ok hE
  obtain ⟨vb, hvb, sc0, hif, -⟩ := Equiv.Whole.Scope.blockRel_at hR ht
  have hv : vblockOf w d j.target = some tb := by simp [vblockOf, hlab, htb]
  rw [hv] at hvb; cases hvb
  simp only [Nat.ne_of_gt hpos, ↓reduceIte] at hif
  obtain ⟨-, -, -, -, -, hpp, -⟩ := hif
  exact phiOk_of_phiArgsRel hS hA hpp (by simpa using hargs)

/-- **A related terminator types the φ entries of every successor for its block**, given the scope
typing at the terminator and LLVM2Lean's terminator check. -/
theorem term_phis_ok {m : Module} {w : FnWit} {d : Equiv.Corr.VDef} {fn : Func}
    (hR : FuncRel m w d fn) {env : List (raw_id × dtyp)} {sc : Equiv.Corr.Scope}
    {Γ : LLVM2Lean.IR.Ctx} (hS : ScopeTy env sc Γ) {src : block_id} {l : Label}
    {vt : terminator dtyp} {t : LLVM2Lean.IR.Term}
    (hT : Equiv.Corr.TermRel m d.df_instrs.blks w sc src fn.ty.ret vt t)
    (hW : LLVM2Lean.IR.Term.wf m fn l Γ t = .ok ()) :
    ∀ tgt ∈ Equiv.Corr.termSuccs vt, ∀ tb, Equiv.Corr.findBlock tgt d.df_instrs.blks = some tb →
      ∀ x fm dt ins md, ((x, Phi fm dt ins), md) ∈ tb.blk_phis → ∀ e, (src, e) ∈ ins →
        opTyOk env (dt, e) = true := by
  simp only [LLVM2Lean.IR.Term.wf, LLVM2Lean.IR.Check.bind_eq_ok,
    LLVM2Lean.IR.Check.allOk_eq_ok] at hW
  have hE := hW.2.2
  intro tgt htgt tb htb
  cases hT with
  | ret | retVoid | unreachable => simp [Equiv.Corr.termSuccs] at htgt
  | condBr _ h1 h2 =>
    simp only [Equiv.Corr.termSuccs, List.mem_cons, List.not_mem_nil, or_false] at htgt
    rcases htgt with rfl | rfl
    · exact jump_phis_ok hR hS h1 (hE _ (by simp [LLVM2Lean.IR.Term.edges])) htb
    · exact jump_phis_ok hR hS h2 (hE _ (by simp [LLVM2Lean.IR.Term.edges])) htb
  | br h1 =>
    simp only [Equiv.Corr.termSuccs, List.mem_cons, List.not_mem_nil, or_false] at htgt
    subst htgt
    exact jump_phis_ok hR hS h1 (hE _ (by simp [LLVM2Lean.IR.Term.edges])) htb
  | @switch sz e c dflt jd brs cs _ hd hC =>
    simp only [Equiv.Corr.termSuccs, List.mem_cons, List.mem_map] at htgt
    rcases htgt with rfl | ⟨⟨k, tg⟩, hk, rfl⟩
    · exact jump_phis_ok hR hS hd (hE _ (by simp [LLVM2Lean.IR.Term.edges])) htb
    · have hE' : ∀ p ∈ cs, LLVM2Lean.IR.Edge.wf m fn l ⟨Γ, [], false, p.2⟩ = .ok () :=
        fun p hp => hE _ (by
          simp only [LLVM2Lean.IR.Term.edges, List.mem_cons, List.mem_map]
          exact .inr ⟨p, hp, rfl⟩)
      clear hd hW hE
      induction hC with
      | nil => cases hk
      | @cons x tg' j rest cs' hj _ ih =>
        rcases List.mem_cons.1 hk with hk | hk
        · cases hk
          exact jump_phis_ok hR hS hj (hE' _ (List.mem_cons_self ..)) htb
        · exact ih hk (fun p hp => hE' p (List.mem_cons_of_mem _ hp))

/-- **The successors of every labelled block have their φ entries for that block typed**, under
`fn_blocks_ok`'s premises. -/
theorem fn_succ_phis_ok {q : mcfg dtyp} {m : Module} {w : FnWit} {d : Equiv.Corr.VDef} {fn : Func}
    (hR : FuncRel m w d fn) (hW : Func.wf m fn = .ok ())
    (hT : Equiv.Bridge.TyRelList (paramTys q (dc_name (df_prototype d))) fn.ty.params)
    (hva : ∀ (l : Label) (b : Block) c, fn.blocks[l]? = some b → Inst.call c ∈ b.insts →
      c.fty.varargs = false)
    {l : Label} {b : Block} (hb : fn.blocks[l]? = some b) {vb : Equiv.Corr.VBlock}
    (hvb : vblockOf w d l = some vb) :
    ∀ tgt ∈ Equiv.Corr.termSuccs vb.blk_term.1.2, ∀ tb, Equiv.Corr.findBlock tgt d.df_instrs.blks = some tb →
      ∀ x fm dt ins md, ((x, Phi fm dt ins), md) ∈ tb.blk_phis → ∀ e, (vb.blk_id, e) ∈ ins →
        opTyOk (tyEnv q d) (dt, e) = true := by
  have hN := hR.defsNodup
  obtain ⟨vb', hvb', sc0, -, -, -, -, hsc, hTR⟩ := Equiv.Whole.Scope.blockRel_at hR hb
  rw [hvb] at hvb'; cases hvb'
  have hS := scopeTy_end hR hW (scopeTy_args hN hR.len hT)
    (fun _ _ hv _ _ _ _ _ hm => envTy_phi hN (vblockOf_mem hv).1 hm)
    (fun _ _ hv _ _ _ _ hm hd => envTy_code hN (vblockOf_mem hv).1 hm hd) hva l _ hsc
  exact term_phis_ok hR hS hTR (LLVM2Lean.IR.Block.wf_facts (LLVM2Lean.IR.Func.wf_block hW hb)).term

end Fn

/-! ## Calls -/

section Varargs
open LLVM2Lean.IR (Module Func Block Label Inst)

theorem callL4_va {ha : Bool} {c : LLVM2Lean.IR.Call} (h : Equiv.Corr.callL4 ha c = true) :
    c.fty.varargs = false := by
  unfold Equiv.Corr.callL4 at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h.1.1.1.2

theorem callL5_va {ha : Bool} {c : LLVM2Lean.IR.Call} (h : Equiv.Corr.callL5 ha c = true) :
    c.fty.varargs = false := by
  unfold Equiv.Corr.callL5 at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h.1.1.1.2

theorem blocks_zipIdx {fn : Func} {l : Label} {b : Block} (hb : fn.blocks[l]? = some b) :
    (b, l) ∈ fn.blocks.toList.zipIdx := by
  rw [List.mem_zipIdx_iff_getElem?, Array.getElem?_toList]; simpa using hb

/-- **No variadic call in an F4 or F5 module.** -/
theorem noVa_of_body {m : Module} (h : Equiv.Corr.bodyL4? false m = true ∨ Equiv.Corr.bodyL5? false m = true)
    {fn : Func} (hfn : fn ∈ m.funcs) (l : Label) (b : Block) c
    (hb : fn.blocks[l]? = some b) (hc : Inst.call c ∈ b.insts) : c.fty.varargs = false := by
  rcases h with h | h
  · simp only [Equiv.Corr.bodyL4?, Bool.and_eq_true, Array.all_eq_true_iff_forall_mem] at h
    have hf := h.2 fn hfn
    simp only [Equiv.Corr.funcL4, Bool.and_eq_true, List.all_eq_true] at hf
    have hbl := hf.1.2 _ (blocks_zipIdx hb)
    simp only [Equiv.Corr.blockL4, Bool.and_eq_true, List.all_eq_true] at hbl
    exact callL4_va (hbl.1.2 _ hc)
  · simp only [Equiv.Corr.bodyL5?, Bool.and_eq_true, Array.all_eq_true_iff_forall_mem] at h
    have hf := h.2 fn hfn
    simp only [Equiv.Corr.funcL5, Bool.and_eq_true, List.all_eq_true] at hf
    have hbl := hf.1.2 _ (blocks_zipIdx hb)
    simp only [Equiv.Corr.blockL5, Bool.and_eq_true, List.all_eq_true] at hbl
    exact callL5_va (hbl.1.2 _ hc)

end Varargs

section Calls
open LLVM2Lean.IR (Module Func Block Label Inst)
open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Equiv.Corr (CodeRel InstRel CallRel CalleeRel CallTyRel ArgsRel)
open Equiv.Bridge (TyRel TyRelList)

theorem codeRel_mem {m : Module} : ∀ {sc : Equiv.Corr.Scope} {code : Equiv.Corr.VCode} {insts : List Inst},
    CodeRel m sc code insts → ∀ e ∈ code, ∃ sc' i, InstRel m sc' e.1.1 e.1.2 e.2 i ∧ i ∈ insts := by
  intro sc code insts h
  induction h with
  | nil => simp
  | cons hI _ _ ih =>
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨_, _, hI, List.mem_cons_self ..⟩
    · obtain ⟨sc', i, h1, h2⟩ := ih e he
      exact ⟨sc', i, h1, List.mem_cons_of_mem _ h2⟩

theorem argsRel_tys {m : Module} {sc : Equiv.Corr.Scope} : ∀ {cps : List LLVM2Lean.IR.ParamAttrs}
    {args : List ((dtyp × Equiv.Corr.VExp) × List param_attr)} {as : List LLVM2Lean.IR.Arg},
    ArgsRel m sc cps args as → TyRelList (args.map fun a => a.1.1) (as.map (·.ty)) := by
  intro cps args as h
  induction h with
  | nil => exact .nil
  | cons _ _ ht _ _ ih => exact .cons ht ih

/-- Two functions of a module with distinct names (`CorrWith`'s name clause) and one name are one. -/
theorem fn_idx_unique {m : Module}
    (hN : (m.globals.toList.map (·.name) ++ m.decls.toList.map (·.name) ++
      m.funcs.toList.map (·.name)).Nodup)
    {f g : Nat} {fn fn' : Func} (hf : m.funcs[f]? = some fn) (hg : m.funcs[g]? = some fn')
    (he : fn.name = fn'.name) : f = g := by
  have hN' : (m.funcs.toList.map (·.name)).Nodup := (List.nodup_append.1 hN).2.1
  obtain ⟨hfl, rfl⟩ := Array.getElem?_eq_some_iff.1 hf
  obtain ⟨hgl, rfl⟩ := Array.getElem?_eq_some_iff.1 hg
  have := (List.Nodup.getElem_inj hN' (i := f) (j := g) (hi := by simpa using hfl)
    (hj := by simpa using hgl)).1 (by simpa using he)
  exact this

theorem fn_decl_names {m : Module}
    (hN : (m.globals.toList.map (·.name) ++ m.decls.toList.map (·.name) ++
      m.funcs.toList.map (·.name)).Nodup)
    {f d : Nat} {fn : Func} {dc : LLVM2Lean.IR.Decl} (hf : m.funcs[f]? = some fn)
    (hd : m.decls[d]? = some dc) : dc.name ≠ fn.name := by
  have h := (List.nodup_append.1 (List.nodup_append.1 hN).1).2.2
  have h1 := Array.mem_toList_iff.2 (Array.mem_of_getElem? hf)
  have h2 := Array.mem_toList_iff.2 (Array.mem_of_getElem? hd)
  intro he
  have hN2 := (List.nodup_append.1 hN).2.2
  exact hN2 dc.name (List.mem_append_right _ (List.mem_map_of_mem h2)) fn.name
    (List.mem_map_of_mem h1) he

/-- **A related direct call of a definition is at the definition's type**: the call's result type
is related to the callee's return type, its argument types to the callee's parameter types. -/
theorem call_site_tys {m : Module} {sc : Equiv.Corr.Scope} {id : instr_id} {t : dtyp}
    {g : function_id} {args : List ((dtyp × Equiv.Corr.VExp) × List param_attr)}
    {anns : List (annotation dtyp)} {obs : List (operand_bundle dtyp)} {md : Equiv.Corr.VMd}
    {i : Inst}
    (hI : InstRel m sc id (.INSTR_Call (t, .EXP_Ident (.ID_Global g)) args anns obs) md i)
    (hsh : i.shapeOk m = .ok ()) (hva : ∀ c, i = .call c → c.fty.varargs = false)
    (hN : (m.globals.toList.map (·.name) ++ m.decls.toList.map (·.name) ++
      m.funcs.toList.map (·.name)).Nodup)
    (hni : Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic g = false)
    {f : Nat} {fn : Func} (hf : m.funcs[f]? = some fn) (hg : g = .Name (string.ofString fn.name)) :
    TyRel t fn.ty.ret ∧ TyRelList (args.map fun a => a.1.1) fn.ty.params := by
  cases hI with
  | @call _ _ _ _ _ _ _ c hC =>
  have hv := hva c rfl
  obtain ⟨s, he, -, hcal, hty, hargs, -⟩ := hC
  cases he
  cases hg
  have hsh' : LLVM2Lean.IR.Call.shapeOk m c = .ok () := by
    simp only [LLVM2Lean.IR.Inst.shapeOk, LLVM2Lean.IR.Check.bind_eq_ok] at hsh; exact hsh.1
  have hF := (LLVM2Lean.IR.Call.shapeOk_facts hsh').2
  simp only [CallTyRel, hv, Bool.false_eq_true, ↓reduceIte] at hty
  generalize hcl : c.callee = cl at hcal hF
  cases hcal with
  | @defined f' fn' hf' hn' =>
    have hnm : fn'.name = fn.name := Equiv.Corr.ofString_inj hn'
    have := fn_idx_unique hN hf' hf hnm
    subst this
    rw [hf] at hf'; cases hf'
    simp only at hF
    obtain ⟨fn'', hfn'', hty'⟩ := hF
    rw [hf] at hfn''; cases hfn''
    rw [hty']
    refine ⟨hty.1, ?_⟩
    rw [hty.2]; exact argsRel_tys hargs
  | @external d dc hd hn' =>
    exact absurd (Equiv.Corr.ofString_inj hn') (fn_decl_names hN hf hd)
  | @intrinsic i' hi =>
    exfalso
    unfold Equiv.Corr.memIntr? at hi
    simp only [Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic] at hni
    split at hi <;> simp_all

/-- **Every direct call of a definition in a labelled block is at the definition's type.** -/
theorem block_call_tys {m : Module} {w : Equiv.Corr.FnWit} {d : Equiv.Corr.VDef} {fn : Func}
    (hR : Equiv.Corr.FuncRel m w d fn) (hW : Func.wf m fn = .ok ())
    (hva : ∀ (l : Label) (b : Block) c, fn.blocks[l]? = some b → Inst.call c ∈ b.insts →
      c.fty.varargs = false)
    (hN : (m.globals.toList.map (·.name) ++ m.decls.toList.map (·.name) ++
      m.funcs.toList.map (·.name)).Nodup)
    {l : Label} {vb : Equiv.Corr.VBlock} (hvb : Equiv.Whole.Scope.vblockOf w d l = some vb)
    {id : instr_id} {t : dtyp} {g : function_id}
    {args : List ((dtyp × Equiv.Corr.VExp) × List param_attr)}
    {anns : List (annotation dtyp)} {obs : List (operand_bundle dtyp)} {md : Equiv.Corr.VMd}
    (hm : ((id, .INSTR_Call (t, .EXP_Ident (.ID_Global g)) args anns obs), md) ∈ vb.blk_code)
    (hni : Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic g = false)
    {f : Nat} {fn' : Func} (hf : m.funcs[f]? = some fn') (hg : g = .Name (string.ofString fn'.name)) :
    TyRel t fn'.ty.ret ∧ TyRelList (args.map fun a => a.1.1) fn'.ty.params := by
  obtain ⟨b, hb⟩ : ∃ b, fn.blocks[l]? = some b := by
    have hl : l < w.labels.length := by
      unfold Equiv.Whole.Scope.vblockOf at hvb
      cases h : w.labels[l]? with
      | none => simp [h] at hvb
      | some _ => exact (List.getElem?_eq_some_iff.1 h).1
    have : l < fn.blocks.size := hR.labelsLen ▸ hl
    exact ⟨_, Array.getElem?_eq_getElem this⟩
  obtain ⟨vb', hvb', sc0, -, -, -, hC, -⟩ := Equiv.Whole.Scope.blockRel_at hR hb
  rw [hvb] at hvb'; cases hvb'
  have hF := LLVM2Lean.IR.Block.wf_facts (LLVM2Lean.IR.Func.wf_block hW hb)
  obtain ⟨sc', i, hI, hi⟩ := codeRel_mem hC _ hm
  exact call_site_tys hI (Equiv.Corr.shapeOk_of_wfList hF.insts i hi)
    (fun c hc => hva l b c hb (hc ▸ hi)) hN hni hf hg

end Calls

open Vellvm.Syntax.CFG
open LLVM2Lean.IR (Module Func Block Label Inst)
open Equiv.Bridge (TyRel TyRelList)

section Sites

/-- **The call sites are at their callees' types**: every call site of `q` names a function of `m`
whose return and parameter types are related to the site's. -/
def SiteOk (q : mcfg dtyp) (m : Module) : Prop :=
  ∀ s ∈ callSites q, ∀ (f : Nat) (fn : Func), m.funcs[f]? = some fn →
    s.1 = .Name (string.ofString fn.name) → TyRel s.2.1 fn.ty.ret ∧ TyRelList s.2.2 fn.ty.params

theorem tyRelList_length : ∀ {dts : List dtyp} {ts : List LLVM2Lean.IR.Ty}, TyRelList dts ts →
    dts.length = ts.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp [tyRelList_length h]

/-- `paramTys` of a function that is not `@main` and has a call site is the first site's. -/
theorem paramTys_site {q : mcfg dtyp} {m : Module} (hS : SiteOk q m) {g : function_id}
    (hnm : Equiv.Fragment.isMain g = false) (hs : ∃ s ∈ callSites q, s.1 = g)
    {f : Nat} {fn : Func} (hf : m.funcs[f]? = some fn) (hg : g = .Name (string.ofString fn.name)) :
    TyRelList (paramTys q g) fn.ty.params := by
  unfold paramTys
  simp only [hnm, Bool.false_eq_true, ↓reduceIte]
  cases hfd : (callSites q).find? (fun c => c.1 == g) with
  | none =>
    obtain ⟨s, hs, rfl⟩ := hs
    exact absurd (List.find?_eq_none.1 hfd s hs) (by simp)
  | some s =>
    obtain ⟨g', t, ts⟩ := s
    have hm := List.mem_of_find?_eq_some hfd
    have he : g' = g := by simpa using List.find?_some hfd
    subst he
    exact (hS _ hm f fn hf hg).2

theorem corrWith_names {ws : List Equiv.Corr.FnWit} {q : Equiv.Corr.VProg} {m : Module}
    (hcw : Equiv.Corr.CorrWith ws q m) :
    (m.globals.toList.map (·.name) ++ m.decls.toList.map (·.name) ++
      m.funcs.toList.map (·.name)).Nodup := by
  obtain ⟨-, -, -, -, -, -, hN, -⟩ := hcw; exact hN

/-- **`SiteOk` from `CorrWith`**, for call sites in labelled blocks (`hCS`), with no variadic call
and no definition named as a Vellvm intrinsic. -/
theorem siteOk_of {ws : List Equiv.Corr.FnWit} {q : Equiv.Corr.VProg} {m : Module}
    (hcw : Equiv.Corr.CorrWith ws q m)
    (hva : ∀ fn ∈ m.funcs, ∀ (l : Label) (b : Block) c, fn.blocks[l]? = some b →
      Inst.call c ∈ b.insts → c.fty.varargs = false)
    (hni : (Equiv.Corr.defNamesD q).all
      (fun n => !Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic n) = true)
    (hCS : ∀ s ∈ callSites q, ∃ (k : Nat) (d : Equiv.Corr.VDef) (w : Equiv.Corr.FnWit) (fn : Func)
      (l : Label) (vb : Equiv.Corr.VBlock) (id : instr_id)
      (args : List ((dtyp × Equiv.Corr.VExp) × List param_attr)) (anns : List (annotation dtyp))
      (obs : List (operand_bundle dtyp)) (md : Equiv.Corr.VMd),
      q.m_definitions[k]? = some d ∧ ws[k]? = some w ∧ m.funcs[k]? = some fn ∧
      Equiv.Whole.Scope.vblockOf w d l = some vb ∧
      ((id, .INSTR_Call (s.2.1, .EXP_Ident (.ID_Global s.1)) args anns obs), md) ∈ vb.blk_code ∧
      s.2.2 = args.map fun a => a.1.1) :
    SiteOk q m := by
  intro s hs f fn' hf hg
  obtain ⟨k, d, w, fn, l, vb, id, args, anns, obs, md, hd, hw, hfk, hvb, hm, hts⟩ := hCS s hs
  obtain ⟨d', w', hd', hw', hR, hW⟩ := Equiv.Whole.Scope.of_corrWith hcw hfk
  rw [hd] at hd'; cases hd'; rw [hw] at hw'; cases hw'
  obtain ⟨d'', w'', hd'', -, hR'', -⟩ := Equiv.Whole.Scope.of_corrWith hcw hf
  have hnI : Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic s.1 = false := by
    have hmem : s.1 ∈ Equiv.Corr.defNamesD q := by
      unfold Equiv.Corr.defNamesD
      exact List.mem_map.2 ⟨d'', List.mem_of_getElem? hd'', by rw [hR''.name, hg]⟩
    simpa using List.all_eq_true.1 hni _ hmem
  rw [hts]
  exact block_call_tys hR hW (hva fn (Array.mem_of_getElem? hfk)) (corrWith_names hcw) hvb hm hnI
    hf hg

end Sites


section Reach
open Vellvm.Syntax.CFG
open LLVM2Lean.IR (Module Func Block Label Inst)
open Equiv.Corr (FuncRel FnWit)
open Equiv.Whole.Scope (vblockOf vblockOf_mem)

/-- **A related terminator jumps to labelled blocks**: each successor of a related terminator is
a label (`JumpRel`'s `w.labels[j.target]? = some tgt`). -/
theorem termSuccs_labels {m : Module} {bs : List Equiv.Corr.VBlock} {w : FnWit}
    {sc : Equiv.Corr.Scope} {src : block_id} {ret : LLVM2Lean.IR.Ty} {vt : terminator dtyp}
    {t : LLVM2Lean.IR.Term} (hT : Equiv.Corr.TermRel m bs w sc src ret vt t) :
    ∀ tgt ∈ Equiv.Corr.termSuccs vt, tgt ∈ w.labels := by
  have hJ : ∀ {tgt j}, Equiv.Corr.JumpRel m bs w sc src tgt j → tgt ∈ w.labels :=
    fun h => List.mem_of_getElem? h.2.1
  intro tgt htgt
  cases hT with
  | ret | retVoid | unreachable => simp [Equiv.Corr.termSuccs] at htgt
  | condBr _ h1 h2 =>
    simp only [Equiv.Corr.termSuccs, List.mem_cons, List.not_mem_nil, or_false] at htgt
    rcases htgt with rfl | rfl
    · exact hJ h1
    · exact hJ h2
  | br h1 =>
    simp only [Equiv.Corr.termSuccs, List.mem_cons, List.not_mem_nil, or_false] at htgt
    subst htgt; exact hJ h1
  | switch _ hd hC =>
    simp only [Equiv.Corr.termSuccs, List.mem_cons, List.mem_map] at htgt
    rcases htgt with rfl | ⟨⟨k, tg⟩, hk, rfl⟩
    · exact hJ hd
    · induction hC with
      | nil => cases hk
      | cons hj _ ih =>
        rcases List.mem_cons.1 hk with hk | hk
        · cases hk; exact hJ hj
        · exact ih hk

/-- **The labels are closed under the successors of their blocks.** -/
theorem labels_closed {m : Module} {w : FnWit} {d : Equiv.Corr.VDef} {fn : Func}
    (hR : FuncRel m w d fn) {bid : block_id} (hbid : bid ∈ w.labels) {vb : Equiv.Corr.VBlock}
    (hf : Equiv.Corr.findBlock bid d.df_instrs.blks = some vb) :
    ∀ tgt ∈ Equiv.Corr.termSuccs vb.blk_term.1.2, tgt ∈ w.labels := by
  obtain ⟨l, hl⟩ := List.mem_iff_getElem?.1 hbid
  have hls : l < fn.blocks.size := hR.labelsLen ▸ (List.getElem?_eq_some_iff.1 hl).1
  obtain ⟨vb', hvb', sc0, -, -, -, -, -, hTR⟩ :=
    Equiv.Whole.Scope.blockRel_at hR (Array.getElem?_eq_getElem hls)
  have hv : vblockOf w d l = some vb := by simp [vblockOf, hl, hf]
  rw [hv] at hvb'; cases hvb'
  exact termSuccs_labels hTR

theorem reachStep_sub {bs : List Equiv.Corr.VBlock} {L : List block_id}
    (hL : ∀ bid ∈ L, ∀ vb, Equiv.Corr.findBlock bid bs = some vb →
      ∀ tgt ∈ Equiv.Corr.termSuccs vb.blk_term.1.2, tgt ∈ L)
    {S : List block_id} (hS : ∀ x ∈ S, x ∈ L) : ∀ x ∈ reachStep bs S, x ∈ L := by
  intro x hx
  simp only [reachStep, List.mem_append, List.mem_flatMap, List.mem_filterMap,
    List.mem_filter] at hx
  rcases hx with hx | ⟨vb, ⟨bid, hbid, hf⟩, hx, -⟩
  · exact hS x hx
  · exact hL bid (hS bid hbid) vb hf x hx

theorem reachIdsF_sub {bs : List Equiv.Corr.VBlock} {L : List block_id}
    (hL : ∀ bid ∈ L, ∀ vb, Equiv.Corr.findBlock bid bs = some vb →
      ∀ tgt ∈ Equiv.Corr.termSuccs vb.blk_term.1.2, tgt ∈ L) :
    ∀ (n : Nat) {S : List block_id}, (∀ x ∈ S, x ∈ L) → ∀ x ∈ reachIdsF bs n S, x ∈ L
  | 0, _, hS => hS
  | n + 1, _, hS => reachIdsF_sub hL n (reachStep_sub hL hS)

/-- **Every reachable block is a labelled block** (`vblockOf`): `init` is label 0, and the labels
are closed under the successors of their blocks (`labels_closed`). -/
theorem reachB_labelled {m : Module} {w : FnWit} {d : Equiv.Corr.VDef} {fn : Func}
    (hR : FuncRel m w d fn) : ∀ b ∈ reachB d.df_instrs, ∃ l, vblockOf w d l = some b := by
  intro b hb
  simp only [reachB, List.mem_filterMap] at hb
  obtain ⟨bid, hbid, hf⟩ := hb
  have hsub := reachIdsF_sub (bs := d.df_instrs.blks) (L := w.labels)
    (fun _ h vb hf => labels_closed hR h hf) _
    (S := [d.df_instrs.init]) (by
      intro x hx; rw [List.mem_singleton.1 hx]; exact List.mem_of_getElem? hR.label0) bid hbid
  obtain ⟨l, hl⟩ := List.mem_iff_getElem?.1 hsub
  exact ⟨l, by simp [vblockOf, hl, hf]⟩

/-- A labelled block has an LLVM2Lean block at its label. -/
theorem block_of_vblockOf {m : Module} {w : FnWit} {d : Equiv.Corr.VDef} {fn : Func}
    (hR : FuncRel m w d fn) {l : Label} {vb : Equiv.Corr.VBlock} (hvb : vblockOf w d l = some vb) :
    ∃ b, fn.blocks[l]? = some b := by
  have hl : l < w.labels.length := by
    unfold vblockOf at hvb
    cases h : w.labels[l]? with
    | none => simp [h] at hvb
    | some _ => exact (List.getElem?_eq_some_iff.1 h).1
  exact ⟨_, Array.getElem?_eq_getElem (hR.labelsLen ▸ hl)⟩

end Reach


section Assembly
open Vellvm.Syntax.CFG
open LLVM2Lean.IR (Module Func Block Label Inst)
open Equiv.Corr (FuncRel FnWit CorrWith)
open Equiv.Whole.Scope (vblockOf vblockOf_mem)

/-- The function and witness at a definition's index. -/
theorem fn_of_def {ws : List FnWit} {q : Equiv.Corr.VProg} {m : Module} (hcw : CorrWith ws q m)
    {k : Nat} {d : Equiv.Corr.VDef} (hd : q.m_definitions[k]? = some d) :
    ∃ w fn, ws[k]? = some w ∧ m.funcs[k]? = some fn ∧ FuncRel m w d fn ∧
      Func.wf m fn = .ok () := by
  have hlen := Equiv.Whole.EntryF1.forall3_len hcw.funcs
  have hk : k < m.funcs.size := by
    have := (List.getElem?_eq_some_iff.1 hd).1; rw [hlen] at this; simpa using this
  obtain ⟨d', w, hd', hw, hR, hW⟩ := Equiv.Whole.Scope.of_corrWith hcw (Array.getElem?_eq_getElem hk)
  rw [hd] at hd'; cases hd'
  exact ⟨w, _, hw, Array.getElem?_eq_getElem hk, hR, hW⟩

/-- Two definitions of one name are one (`CorrWith`'s distinct function names). -/
theorem def_idx_unique {ws : List FnWit} {q : Equiv.Corr.VProg} {m : Module} (hcw : CorrWith ws q m)
    {k k' : Nat} {d d' : Equiv.Corr.VDef} (hd : q.m_definitions[k]? = some d)
    (hd' : q.m_definitions[k']? = some d')
    (he : d.df_prototype.dc_name = d'.df_prototype.dc_name) : k = k' := by
  obtain ⟨w, fn, -, hf, hR, -⟩ := fn_of_def hcw hd
  obtain ⟨w', fn', -, hf', hR', -⟩ := fn_of_def hcw hd'
  rw [hR.name, hR'.name] at he
  exact fn_idx_unique (corrWith_names hcw) hf hf' (Equiv.Corr.ofString_inj (raw_id.Name.inj he))

/-- **`@main`'s `paramTys`** (`mainParamTys`, from its arity) are related to its parameter types,
which are `mainSigL`'s. -/
theorem paramTys_main {ws : List FnWit} {q : Equiv.Corr.VProg} {m : Module} (hcw : CorrWith ws q m)
    (hmain : ∀ (k : Nat) (fn : Func), m.funcs[k]? = some fn → fn.name = "main" →
      Equiv.Corr.mainSigL fn.ty = true)
    {k : Nat} {d : Equiv.Corr.VDef} {w : FnWit} {fn : Func} (hd : q.m_definitions[k]? = some d)
    (hf : m.funcs[k]? = some fn) (hR : FuncRel m w d fn)
    (hism : Equiv.Fragment.isMain d.df_prototype.dc_name = true) :
    TyRelList (paramTys q d.df_prototype.dc_name) fn.ty.params := by
  unfold paramTys mainParamTys
  simp only [hism, ↓reduceIte]
  cases hfd : q.m_definitions.find? (fun d' => dc_name (df_prototype d') == dc_name (df_prototype d)) with
  | none => exact absurd (List.find?_eq_none.1 hfd d (List.mem_of_getElem? hd)) (by simp)
  | some d' =>
    have hm := List.mem_of_find?_eq_some hfd
    have he : d'.df_prototype.dc_name = d.df_prototype.dc_name := by simpa using List.find?_some hfd
    obtain ⟨k', hk'⟩ := List.mem_iff_getElem?.1 hm
    have := def_idx_unique hcw hk' hd he; subst this; rw [hd] at hk'; cases hk'
    have hname : fn.name = "main" := Equiv.Corr.name_main_iff.1 (hR.name ▸ hism)
    have hsig := hmain _ fn hf hname
    unfold Equiv.Corr.mainSigL at hsig; simp only [decide_eq_true_eq] at hsig
    have hlen := hR.len
    rcases hsig with hty | hty <;> rw [hty] at hlen ⊢
    · simp only [List.length_nil, List.length_eq_zero_iff] at hlen
      simp only [hlen, List.isEmpty_nil, ↓reduceIte]; exact .nil
    · have hne : (df_args d).isEmpty = false := by
        cases h : df_args d with
        | nil => rw [h] at hlen; simp at hlen
        | cons _ _ => rfl
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact .cons (.int _) (.cons .ptr .nil)

/-- **A live related definition passes `defTyOk`**: its reachable blocks are labelled
(`reachB_labelled`), so `fn_blocks_ok` and `fn_succ_phis_ok` apply. -/
theorem defTyOk_of {q : mcfg dtyp} {m : Module} {w : FnWit} {d : Equiv.Corr.VDef} {fn : Func}
    (hR : FuncRel m w d fn) (hW : Func.wf m fn = .ok ())
    (hT : TyRelList (paramTys q (dc_name (df_prototype d))) fn.ty.params)
    (hva : ∀ (l : Label) (b : Block) c, fn.blocks[l]? = some b → Inst.call c ∈ b.insts →
      c.fty.varargs = false) :
    defTyOk q d = true := by
  unfold defTyOk
  simp only [Bool.and_eq_true, List.all_eq_true]
  refine ⟨fun b hb => ?_, ?_⟩
  · obtain ⟨l, hvb⟩ := reachB_labelled hR b hb
    obtain ⟨bl, hbl⟩ := block_of_vblockOf hR hvb
    have h := fn_blocks_ok hR hW hT hva hbl hvb
    simp only [List.all_eq_true, Bool.and_eq_true] at h
    exact h
  · unfold phiEdgesOk
    simp only [List.all_eq_true]
    intro sb hsb tgt htgt
    obtain ⟨l, hvb⟩ := reachB_labelled hR sb hsb
    obtain ⟨bl, hbl⟩ := block_of_vblockOf hR hvb
    have H := fn_succ_phis_ok hR hW hT hva hbl hvb tgt htgt
    split
    · rename_i tb htb
      simp only [List.all_eq_true]
      rintro ⟨⟨x, ⟨fm, t, args⟩⟩, md⟩ hph ⟨src, e⟩ hse
      simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne]
      by_cases hs : src = sb.blk_id
      · subst hs; exact .inr (H tb htb x fm t args md hph e hse)
      · exact .inl hs
    · rfl

/-- **Each call site comes from the code of a labelled block.** -/
theorem callSites_from {ws : List FnWit} {q : Equiv.Corr.VProg} {m : Module} (hcw : CorrWith ws q m) :
    ∀ s ∈ callSites q, ∃ (k : Nat) (d : Equiv.Corr.VDef) (w : Equiv.Corr.FnWit) (fn : Func)
      (l : Label) (vb : Equiv.Corr.VBlock) (id : instr_id)
      (args : List ((dtyp × Equiv.Corr.VExp) × List param_attr)) (anns : List (annotation dtyp))
      (obs : List (operand_bundle dtyp)) (md : Equiv.Corr.VMd),
      q.m_definitions[k]? = some d ∧ ws[k]? = some w ∧ m.funcs[k]? = some fn ∧
      Equiv.Whole.Scope.vblockOf w d l = some vb ∧
      ((id, .INSTR_Call (s.2.1, .EXP_Ident (.ID_Global s.1)) args anns obs), md) ∈ vb.blk_code ∧
      s.2.2 = args.map fun a => a.1.1 := by
  intro s hs
  unfold callSites at hs
  simp only [List.mem_flatMap, List.mem_filterMap] at hs
  obtain ⟨d, hd, b, hb, ⟨⟨id, i⟩, md⟩, hm, hi⟩ := hs
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hd
  obtain ⟨w, fn, hw, hf, hR, -⟩ := fn_of_def hcw hk
  obtain ⟨l, hvb⟩ := reachB_labelled hR b hb
  split at hi
  · rename_i t' g' args' anns' obs' heq
    cases hi
    subst heq
    exact ⟨k, d, w, fn, l, b, id, args', anns', obs', md, hk, hw, hf, hvb, hm, rfl⟩
  · cases hi

/-- **The calls agree with their callees** (`callTyOk`): arity and parameter types from `SiteOk`
and `paramTys`' relation (`TyRelList.inj'`), and each reachable `ret` from `TermRel`
(`TyRel.inj`). -/
theorem callTyOk_of {ws : List FnWit} {q : Equiv.Corr.VProg} {m : Module} (hcw : CorrWith ws q m)
    (hS : SiteOk q m)
    (hP : ∀ (k : Nat) (d : Equiv.Corr.VDef) (fn : Func), q.m_definitions[k]? = some d →
      m.funcs[k]? = some fn →
      (∃ s ∈ callSites q, s.1 = d.df_prototype.dc_name) →
      TyRelList (paramTys q d.df_prototype.dc_name) fn.ty.params) :
    callTyOk q = true := by
  unfold callTyOk
  simp only [List.all_eq_true]
  rintro ⟨g, t, ts⟩ hs d hd
  simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, Bool.and_eq_true,
    beq_iff_eq, List.all_eq_true]
  by_cases hg : d.df_prototype.dc_name = g
  · right
    subst hg
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hd
    obtain ⟨w, fn, -, hf, hR, hW⟩ := fn_of_def hcw hk
    obtain ⟨hret, hps⟩ := hS _ hs k fn hf hR.name
    have hpt := hP k d fn hk hf ⟨_, hs, rfl⟩
    have heq : ts = paramTys q d.df_prototype.dc_name :=
      Equiv.Sim.Instr.TyRelList.inj' hps hpt rfl
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [tyRelList_length hps, hR.len]
    · rw [heq]; exact dtEqL_refl _
    · intro b hb
      obtain ⟨l, hvb⟩ := reachB_labelled hR b hb
      obtain ⟨bl, hbl⟩ := block_of_vblockOf hR hvb
      obtain ⟨vb', hvb', sc0, -, -, -, -, -, hTR⟩ := Equiv.Whole.Scope.blockRel_at hR hbl
      rw [hvb] at hvb'; cases hvb'
      split
      · rename_i u e he
        have hu := retTy_of_termRel hTR u e he
        rw [Equiv.Sim.Instr.TyRel.inj hu hret]; exact dtEq_refl _
      · rfl
  · left; exact hg

/-- **`TyOkD` of a `CorrWith`-related program** with no variadic call, no definition named as an
intrinsic, and `@main` at `mainSigL`. -/
theorem tyOk_of_corrWith {ws : List FnWit} {q : Equiv.Corr.VProg} {m : Module}
    (hcw : CorrWith ws q m)
    (hva : ∀ fn ∈ m.funcs, ∀ (l : Label) (b : Block) c, fn.blocks[l]? = some b →
      Inst.call c ∈ b.insts → c.fty.varargs = false)
    (hni : (Equiv.Corr.defNamesD q).all
      (fun n => !Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic n) = true)
    (hmain : ∀ (k : Nat) (fn : Func), m.funcs[k]? = some fn → fn.name = "main" →
      Equiv.Corr.mainSigL fn.ty = true) :
    TyOkD q = true := by
  have hS := siteOk_of hcw hva hni (callSites_from hcw)
  have hP : ∀ (k : Nat) (d : Equiv.Corr.VDef) (fn : Func), q.m_definitions[k]? = some d →
      m.funcs[k]? = some fn →
      (Equiv.Fragment.isMain d.df_prototype.dc_name = true ∨
        ∃ s ∈ callSites q, s.1 = d.df_prototype.dc_name) →
      TyRelList (paramTys q d.df_prototype.dc_name) fn.ty.params := by
    intro k d fn hd hf hl
    obtain ⟨w, fn', -, hf', hR, -⟩ := fn_of_def hcw hd
    rw [hf] at hf'; cases hf'
    by_cases hism : Equiv.Fragment.isMain d.df_prototype.dc_name = true
    · exact paramTys_main hcw hmain hd hf hR hism
    · rcases hl with h | hs
      · exact absurd h hism
      · exact paramTys_site hS (by simpa using hism) hs hf hR.name
  unfold TyOkD
  simp only [Bool.and_eq_true, List.all_eq_true]
  refine ⟨fun d hd => ?_, callTyOk_of hcw hS (fun k d fn hd hf hs => hP k d fn hd hf (.inr hs))⟩
  simp only [Bool.or_eq_true, Bool.not_eq_true']
  cases hlv : liveD q d with
  | false => exact .inl rfl
  | true =>
    right
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hd
    obtain ⟨w, fn, -, hf, hR, hW⟩ := fn_of_def hcw hk
    have hl : Equiv.Fragment.isMain d.df_prototype.dc_name = true ∨
        ∃ s ∈ callSites q, s.1 = d.df_prototype.dc_name := by
      unfold liveD at hlv
      simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hlv
      exact hlv
    exact defTyOk_of hR hW (hP k d fn hk hf hl) (hva fn (Array.mem_of_getElem? hf))

end Assembly


section Top
open LLVM2Lean.IR (Module Func)
open Equiv.Corr (CorrP ProtoRel)

/-- `@main` is at `mainSigL`, from its prototype (`defX`'s `mainProtoOk`, `ProtoRel`). -/
theorem mainSig_of_proto {p : Equiv.Fragment.Prog} {m : Module} (h : ProtoRel p m)
    (hX : ∀ d ∈ Equiv.Fragment.defs p, ∃ k env, Equiv.FragX.defX k p false env d = true) :
    ∀ (k : Nat) (fn : Func), m.funcs[k]? = some fn → fn.name = "main" →
      Equiv.Corr.mainSigL fn.ty = true := by
  intro k fn hf hn
  have hk : k < (Equiv.Fragment.defs p).length := by
    rw [h.1]; exact (Array.getElem?_eq_some_iff.1 hf).1
  have hd : (Equiv.Fragment.defs p)[k]? = some (Equiv.Fragment.defs p)[k] :=
    List.getElem?_eq_getElem hk
  have hpr := Equiv.Whole.EntryF2.protoRel_at h hd hf
  obtain ⟨k', env, hx⟩ := hX _ (List.getElem_mem hk)
  have hism : Equiv.Fragment.isMain (Equiv.Fragment.defs p)[k].df_prototype.dc_name = true := by
    rw [hpr.1, hn]; exact Equiv.Corr.name_main_iff.2 rfl
  exact Equiv.Corr.mainSig_of ((Equiv.Whole.EntryF2.defX_proto hx).1 hism) hpr.2

theorem defX_of_F4 {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF4 p) :
    ∀ d ∈ Equiv.Fragment.defs p, ∃ k env, Equiv.FragX.defX k p false env d = true := by
  intro d hd
  obtain ⟨env, h⟩ := (Equiv.Whole.EntryF4.parts_of_F4 hp).2 d hd
  exact ⟨4, env, h⟩

theorem defX_of_F5 {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF5 p) :
    ∀ d ∈ Equiv.Fragment.defs p, ∃ k env, Equiv.FragX.defX k p false env d = true := by
  unfold Equiv.Fragment.InF5 Equiv.FragX.f5? Equiv.FragX.f5fr? Equiv.FragX.fxfr? at hp
  simp only [Bool.and_eq_true, List.all_eq_true] at hp
  obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, hdefs⟩, -⟩, -⟩ := hp
  exact fun d hd => ⟨5, _, hdefs d hd⟩

theorem f5D_notIntr {q : Equiv.Corr.VProg} (h : Equiv.Corr.InF5D q) :
    (Equiv.Corr.defNamesD q).all
      (fun n => !Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic n) = true := by
  unfold Equiv.Corr.InF5D Equiv.Corr.f5frD? at h; simp only [Bool.and_eq_true] at h; simp [h]

/-- **`tyOk_of_corrP`**: on F4/F5, LLVM2Lean's `m.check` gives Vellvm's lowered program `TyOkD`,
through `Corr` (`tyOk_of_corrWith`). -/
theorem tyOk_of_corrP : tyOk_of_corrP_stmt := by
  intro p m hc hp
  obtain ⟨ws, hcw⟩ := hc.1
  rcases hp with hp | hp
  · have hd := Equiv.Corr.lower_F4 p hp
    have hb := Equiv.Corr.bodyF4L_of_corr hc.1 hd
    exact tyOk_of_corrWith hcw (fun fn hfn => noVa_of_body (.inl hb) hfn)
      (Equiv.Corr.f4frD?_notIntr hd) (mainSig_of_proto hc.2 (defX_of_F4 hp))
  · have hd := Equiv.Corr.lower_F5 p hp
    have hb := Equiv.Corr.bodyF5L_of_corr hc.1 hd
    exact tyOk_of_corrWith hcw (fun fn hfn => noVa_of_body (.inr hb) hfn)
      (f5D_notIntr hd) (mainSig_of_proto hc.2 (defX_of_F5 hp))

end Top

end Equiv.Whole.F6Typing
