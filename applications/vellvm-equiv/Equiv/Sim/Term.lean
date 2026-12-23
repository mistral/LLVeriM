import Equiv.Sim.Instr

/-!
# F0 terminators

`term_sim`, the terminator step of the F0 simulation, proved here. For related environments
(`EnvRel`) and a terminator related by `TermRel`, one of:

* `ret`: Vellvm continues with `.inr v`, LLVM2Lean's block is `leaveB` of a related `.ret w`
  (`opd_eval`, `checkAttrs_empty_int`: the return attributes are empty);
* UB on both sides: `unreachable`, `br` on poison, `switch` on poison (Vellvm's messages are
  `errLoc md ++ ": …"`; LLVM2Lean's `asCond` throws `.ub`);
* a jump: `jump_sim` gives the target, the φ-values (`phis_sim`) and the environments after
  the jump (`EnvRel.jump`, under the SSA `Nodup` hypothesis); `condBr` chooses through
  `Integers.eq`/`eq_bits`/`toBV_one`, `switch` through `cases_sim` (`CasesRel`; the literals
  compare alike, `case_eq_lit`; Vellvm's case elaboration never fails, `switchTarget_eq`).

`ret void` is outside F0 (`termOkD false`), so that case is vacuous.
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.Interfaces.Params
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim.VInstr Equiv.Sim.Instr
open Equiv.Bridge (PtrMap TyRel ValRel)
open Equiv.Corr (OpdRel TermRel JumpRel CasesRel PhiArgsRel PhiParamsRel phiIds findBlock atomD termOkD
  phiOkD VPhis VBlock FnWit)
open LLVM2Lean.IR (Env Ctx Val Opd Term Block Func Module FnId Label Ret Outcome Who SemCfg CallTarget
  M St termB leaveB jumpB Edge Mem)
open FVM (Orc blockStep)

set_option autoImplicit false

namespace Equiv.Sim.Term

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

theorem lookup_addAll_not (x : raw_id) : ∀ (vs : List (local_id × dvalue)) (l : local_env),
    x ∉ vs.map Prod.fst → Maps.lookup x (addAll l vs) = Maps.lookup x l
  | [], _, _ => rfl
  | (y, v) :: vs, l, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    show Maps.lookup x (addAll (Maps.add y v l) vs) = _
    rw [lookup_addAll_not x vs _ h.2, Equiv.Sim.RMLaw.lookup_add_ne _ _ (Ne.symm h.1)]

theorem lookup_addAll_mem (x : raw_id) (v : dvalue) : ∀ (vs : List (local_id × dvalue)) (l : local_env),
    (vs.map Prod.fst).Nodup → (x, v) ∈ vs → Maps.lookup x (addAll l vs) = some v
  | [], _, _, h => by cases h
  | (y, w) :: vs, l, hn, h => by
    simp only [List.map_cons, List.nodup_cons] at hn
    show Maps.lookup x (addAll (Maps.add y w l) vs) = _
    rcases List.mem_cons.1 h with h | h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [lookup_addAll_not x vs _ hn.1, Equiv.Sim.RMLaw.lookup_add_eq]
    · exact lookup_addAll_mem x v vs _ hn.2 h

theorem intTyD_eq {dt : dtyp} (h : Equiv.Corr.intTyD dt = true) :
    ∃ sz, dt = .DTYPE_Base (.DTYPE_I sz) := by
  unfold Equiv.Corr.intTyD at h
  split at h
  · exact ⟨_, rfl⟩
  · cases h

theorem ValRel.int_cases {ι : PtrMap} {sz : positive} {v : dvalue} {w : Val}
    (h : ValRel ι (.DTYPE_Base (.DTYPE_I sz)) v w) :
    (∃ x, v = .DVALUE_Base (.DVALUE_I sz x) ∧ w = .int sz.toNat (.val (Equiv.Bridge.Int.toBV sz x))) ∨
    (v = .DVALUE_Base .DVALUE_Poison ∧ w = .int sz.toNat .poison) := by
  cases h with
  | int _ x => exact .inl ⟨x, rfl, rfl⟩
  | poison _ t ht =>
    simp only [Equiv.Bridge.toTy?, Option.some.injEq] at ht
    subst ht; exact .inr ⟨rfl, rfl⟩

theorem getElem?_take_append {α : Type} (a : Array α) (k : Nat) (vs : List α) (lvl : Nat) :
    (a.take k ++ vs.toArray)[lvl]? = if lvl < min k a.size then a[lvl]? else vs[lvl - min k a.size]? := by
  rw [Array.getElem?_append, Array.getElem?_take_eq, Array.take_eq_extract,
    Array.size_extract, Nat.sub_zero]
  by_cases h : lvl < min k a.size
  · simp only [h, ↓reduceIte, show lvl < k by omega]
  · simp only [h, ↓reduceIte, List.getElem?_toArray]

theorem checkAttrs_empty_int [Who] (what : String) (n : Nat) (p : LLVM2Lean.IR.PVal n) :
    (LLVM2Lean.IR.checkAttrs what {} (.int n p) : M Val) = pure (.int n p) := by
  simp only [LLVM2Lean.IR.checkAttrs, show LLVM2Lean.IR.ParamAttrs.unchecked {} = none from rfl]
  simp [LLVM2Lean.IR.ValMd.applyPoison, LLVM2Lean.IR.ValMd.applyLeaf]
  cases p <;> rfl

/-! ## Operands without a type -/

section Opd
variable [Who]

/-- An F0 atom has a value on both sides in any related environments; the values are related at
every type the operand checks at (`opd_sim` needs the type first, a φ's operand has it only from
`PhiParamsRel`). -/
theorem opd_eval {ι : PtrMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env} {ρ : Env}
    {dt : dtyp} {e : exp dtyp} {o : Opd}
    (hE : EnvRel ι sc Γ l ρ) (hO : OpdRel m sc dt e o) (ha : atomD e = true) :
    ∃ (dv : dvalue) (w : Val), atomVal l (some dt) e = some dv ∧ (Opd.eval ρ o : M Val) = pure w ∧
      ∀ t, TyRel dt t → Opd.HasTy m Γ o t → ValRel ι dt dv w := by
  cases hO with
  | loc hx =>
    rename_i x lvl
    obtain ⟨dv, w, t', hl, hρ, hΓ, dt', ht', hv⟩ := hE.2.2 lvl x hx
    refine ⟨dv, w, by simp [atomVal, hl], Opd.eval_loc hρ, fun t ht hc => ?_⟩
    have htt : t' = t := by
      have := hc.2; simp only [hΓ, Option.some.injEq] at this; exact this
    subst htt
    obtain rfl := TyRel.inj ht' ht
    exact hv
  | const hK =>
  cases hK with
  | @int sz x =>
    refine ⟨_, _, rfl, by simp [Opd.eval, LLVM2Lean.IR.Const.eval]; rfl, fun _ _ _ => ?_⟩
    have := ValRel.int (ι := ι) sz (Vellvm.Numeric.Integers.repr sz (Vellvm.Semantics.Attributes.denote_int_syntax x))
    rw [Equiv.Bridge.Int.toBV_repr] at this
    exact this
  | @bool b =>
    cases b
    · exact ⟨_, _, rfl, by simp [Opd.eval, LLVM2Lean.IR.Const.eval]; rfl,
        fun _ _ _ => ValRel.int (ι := ι) .xH Vellvm.Semantics.VellvmIntegers.zero⟩
    · exact ⟨_, _, rfl, by simp [Opd.eval, LLVM2Lean.IR.Const.eval]; rfl,
        fun _ _ _ => ValRel.int (ι := ι) .xH Vellvm.Semantics.VellvmIntegers.one⟩
  | @undef _ t' ht' =>
    exact ⟨_, _, rfl, by simp [Opd.eval, LLVM2Lean.IR.Const.eval], fun _ _ _ => Equiv.Ops.ValRel.poisonOfDtyp ht'⟩
  | @poison _ t' ht' =>
    exact ⟨_, _, rfl, by simp [Opd.eval, LLVM2Lean.IR.Const.eval], fun _ _ _ => Equiv.Ops.ValRel.poisonOfDtyp ht'⟩
  | _ => simp [atomD] at ha

end Opd

/-! ## φ-values across a jump -/

section Phi
variable [Who]

/-- The φ-values of a target for `src` (`PhiArgsRel`'s operands, F0 φ-nodes) exist on both sides:
Vellvm's `phiVals` gives `vs`, whose locals are the φ-nodes' (`phiIds`), LLVM2Lean's
`Opd.evalList` gives `ws`; at each position, at the parameter's type (`PhiParamsRel`) at which
the operand checks (`Edge.wf`), the values are related. -/
theorem phis_sim {ι : PtrMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env} {ρ : Env}
    {src : block_id} (hE : EnvRel ι sc Γ l ρ) :
    ∀ {phis : VPhis} {os : List Opd}, PhiArgsRel m sc src phis os →
    phis.all (fun p => phiOkD p.1.2) = true →
    ∃ (vs : List (local_id × dvalue)) (ws : List Val),
      phiVals l src phis = some vs ∧ (Opd.evalList ρ os : M (List Val)) = pure ws ∧
      vs.map Prod.fst = phiIds phis ∧ ws.length = os.length ∧ os.length = phis.length ∧
      ∀ (ts : List LLVM2Lean.IR.Ty), PhiParamsRel phis ts →
        (∀ p ∈ os.zip ts, Opd.HasTy m Γ p.1 p.2) →
        ∀ (i : Nat) (x : local_id) (v : dvalue) (w : Val) (t : LLVM2Lean.IR.Ty),
          vs[i]? = some (x, v) → ws[i]? = some w → ts[i]? = some t →
          ∃ dt, TyRel dt t ∧ ValRel ι dt v w
  | _, _, .nil, _ => ⟨[], [], rfl, by simp [Opd.evalList], rfl, rfl, rfl, fun _ _ _ i => by simp⟩
  | _, _, @PhiArgsRel.cons _ _ _ x fm dt ins md e o rest os has ho _ hr, hF => by
    simp only [List.all_cons, Bool.and_eq_true] at hF
    obtain ⟨hF1, hFr⟩ := hF
    have ha : atomD e = true := by
      simp only [phiOkD, Bool.and_eq_true, List.all_eq_true] at hF1
      obtain ⟨-, hall⟩ := hF1
      obtain ⟨⟨b, e'⟩, hm, rfl⟩ := List.mem_map.1 (Equiv.Corr.assoc_mem has)
      exact hall _ hm
    obtain ⟨dv, w, h1, h2, h3⟩ := opd_eval hE ho ha
    obtain ⟨vs, ws, g1, g2, g3, g4, g5, g6⟩ := phis_sim hE hr hFr
    refine ⟨(x, dv) :: vs, w :: ws, ?_, ?_, ?_, by simp [g4], by simp [g5], ?_⟩
    · simp [phiVals, has, h1, g1]
    · simp only [Opd.evalList, List.mapM_cons] at g2 ⊢
      rw [h2, g2]; simp
    · simp [phiIds, g3]
    · intro ts hts hty i y v w' t hv hw ht
      cases hts with
      | @cons _ dt' _ _ t0 _ ts' htr hts' =>
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hv hw ht
        obtain ⟨-, rfl⟩ := hv; subst hw; subst ht
        exact ⟨dt, htr, h3 _ htr (hty (o, t0) (by simp))⟩
      | succ i =>
        simp only [List.getElem?_cons_succ] at hv hw ht
        exact g6 ts' hts' (fun p hp => hty p (by simp [hp])) i y v w' t hv hw ht

omit [Who] in
theorem PhiParamsRel.length {phis : VPhis} {ts : List LLVM2Lean.IR.Ty} (h : PhiParamsRel phis ts) :
    ts.length = phis.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

omit [Who] in
/-- **The environments after a jump.** The inherited prefix `k` of related environments, then the
φ-values (`vs` on Vellvm's side, written by `addAll`; `ws` on LLVM2Lean's, pushed by `Env.jump`),
related pointwise at the target's parameter types, agree at the target's scope, given that the
φ-nodes' locals are distinct and not in the inherited prefix. -/
theorem EnvRel.jump {ι : PtrMap} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env} {ρ : Env}
    (hE : EnvRel ι sc Γ l ρ) (k : Nat) (ids : List local_id) (ts : List LLVM2Lean.IR.Ty)
    (vs : List (local_id × dvalue)) (ws : List Val)
    (hids : vs.map Prod.fst = ids) (hws : ws.length = vs.length) (hts : ts.length = vs.length)
    (hrel : ∀ (i : Nat) (x : local_id) (v : dvalue) (w : Val) (t : LLVM2Lean.IR.Ty),
      vs[i]? = some (x, v) → ws[i]? = some w → ts[i]? = some t → ∃ dt, TyRel dt t ∧ ValRel ι dt v w)
    (hN : ((sc.take k).filterMap id ++ ids).Nodup) :
    EnvRel ι (sc.take k ++ ids.map some) (Γ.take k ++ ts.toArray) (addAll l vs) (Env.jump ρ k ws) := by
  obtain ⟨h1, h2, h3⟩ := hE
  have hlen : ids.length = vs.length := by rw [← hids, List.length_map]
  refine ⟨?_, ?_, fun lvl x hx => ?_⟩
  · simp [h1, hlen, hws]
  · simp [h2, hts, hws]
  · rw [LLVM2Lean.IR.Env.getElem?_jump, getElem?_take_append]
    by_cases hl : lvl < min k ρ.size
    · rw [List.getElem?_append_left (by simp; omega)] at hx
      have hxt := hx
      rw [List.getElem?_take, if_pos (by omega)] at hx
      obtain ⟨dv, w, t, hl', hρ, hΓ, dt, ht, hv⟩ := h3 lvl x hx
      have hxn : x ∉ ids := by
        intro hm
        have hx' : x ∈ (sc.take k).filterMap id :=
          List.mem_filterMap.2 ⟨some x, List.mem_of_getElem? hxt, rfl⟩
        exact (List.nodup_append.1 hN).2.2 x hx' x hm rfl
      refine ⟨dv, w, t, ?_, by simp [hl, hρ], by simp [show lvl < min k Γ.size by omega, hΓ], dt, ht, hv⟩
      rw [lookup_addAll_not _ _ _ (hids ▸ hxn), hl']
    · have hsc : (sc.take k).length = min k ρ.size := by simp [h1]
      rw [List.getElem?_append_right (by omega), hsc, List.getElem?_map] at hx
      simp only [Option.map_eq_some_iff, Option.some.injEq] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      generalize hi_def : lvl - min k ρ.size = i at hy
      have hi : i < vs.length := by
        rw [← hlen]; exact (List.getElem?_eq_some_iff.1 hy).1
      obtain ⟨⟨y', v⟩, hv⟩ : ∃ p, vs[i]? = some p := ⟨vs[i], List.getElem?_eq_getElem hi⟩
      have hy' : y' = y := by
        have := congrArg (·.map Prod.fst) hv; simp only [Option.map_some] at this
        rw [← List.getElem?_map, hids, hy] at this; exact (Option.some.inj this).symm
      subst hy'
      obtain ⟨w, hw⟩ : ∃ w, ws[i]? = some w := ⟨ws[i]'(by omega), List.getElem?_eq_getElem _⟩
      obtain ⟨t, ht⟩ : ∃ t, ts[i]? = some t := ⟨ts[i]'(by omega), List.getElem?_eq_getElem _⟩
      obtain ⟨dt, htr, hvr⟩ := hrel i y' v w t hv hw ht
      have hnd : (vs.map Prod.fst).Nodup := hids ▸ (List.nodup_append.1 hN).2.1
      refine ⟨v, w, t, lookup_addAll_mem _ _ _ _ hnd (List.mem_of_getElem? hv), by simp [hl, hw], ?_, dt, htr, hvr⟩
      simp [h2, hi_def, ht, hl]

/-- **A jump** related by `JumpRel` and well formed (`Edge.wf`): both sides go to the same block,
the φ-values exist on both sides, and the environments agree after the jump at the target's
scope. -/
theorem jump_sim {ι : PtrMap} {m : Module} {fn : Func} {bs : List VBlock} {w : FnWit}
    {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env} {ρ : Env} {src tgt : block_id}
    {j : LLVM2Lean.IR.Jump} {lb : Label}
    (hE : EnvRel ι sc Γ l ρ) (hJ : JumpRel m bs w sc src tgt j)
    (hφ : ∀ vb ∈ bs, vb.blk_phis.all (fun p => phiOkD p.1.2) = true)
    (hw : Edge.wf m fn lb ⟨Γ, [], false, j⟩ = .ok ()) (o : Orc) (s : St) :
    ∃ (vb : VBlock) (tb : Block) (vs : List (local_id × dvalue)) (ρ' : Env),
      findBlock tgt bs = some vb ∧ w.labels[j.target]? = some tgt ∧ fn.blocks[j.target]? = some tb ∧
      (blockStep (jumpB fn ρ [] [] j : LLVM2Lean.IR.BMl Ret)).run o s =
        .ret [] (.ok (.inl (j.target, ρ')), s) ∧
      phiVals l src vb.blk_phis = some vs ∧
      (PhiParamsRel vb.blk_phis tb.params →
        ((sc.take tb.inherit).filterMap id ++ phiIds vb.blk_phis).Nodup →
        EnvRel ι (sc.take tb.inherit ++ (phiIds vb.blk_phis).map some)
          (Γ.take tb.inherit ++ tb.params.toArray) (addAll l vs) ρ') := by
  obtain ⟨-, hlab, vb, hfind, hpa⟩ := hJ
  obtain ⟨tb, htb, -, hlen, -, hty, -⟩ := Edge.wf_ok hw
  simp only [List.length_nil, Nat.zero_add, List.drop_zero] at hlen hty
  have hvb : vb ∈ bs := List.mem_of_find?_eq_some hfind
  obtain ⟨vs, ws, g1, g2, g3, g4, g5, g6⟩ := phis_sim hE hpa (hφ vb hvb)
  refine ⟨vb, tb, vs, Env.jump ρ tb.inherit ws, hfind, hlab, htb, ?_, g1, fun hpp hN => ?_⟩
  · simp only [jumpB, FVM.blockStep_lift_bind, LLVM2Lean.IR.block?_of htb]
    have : ρ ++ ([] : List Val).toArray = ρ := by simp
    simp [this, g2]
  · have hvl : vs.length = vb.blk_phis.length := by
      rw [← List.length_map (f := Prod.fst), g3]; simp [phiIds]
    exact EnvRel.jump hE tb.inherit _ tb.params vs ws g3 (by omega)
      (by rw [PhiParamsRel.length hpp]; omega) (g6 tb.params hpp hty) hN

end Phi

/-! ## Switch cases -/

/-- A case literal compares on both sides the same way: Vellvm's `Integers.eq` with the
literal's `repr` (`coerce_integer_to_int`) is LLVM2Lean's `==` with `litBV`. -/
theorem case_eq_lit (sz : positive) (x : Vellvm.Numeric.Integers.bit_int sz) (lit : int_syntax) :
    Vellvm.Numeric.Integers.eq sz x
        (Vellvm.Numeric.Integers.repr sz (Vellvm.Semantics.Attributes.denote_int_syntax lit)) =
      (Equiv.Corr.litBV sz.toNat lit == Equiv.Bridge.Int.toBV sz x) := by
  rw [Equiv.Bridge.Int.eq_bits, Equiv.Bridge.Int.toBV_repr, Bool.beq_comm]
  rfl

/-- Vellvm's elaboration of the case list never fails: every literal is `repr`'d at its width. -/
def swElab (d : tint_literal × block_id) : dvalue × block_id :=
  match d with
  | (TInt_Literal sz x, id) =>
    (DVALUE_Base (DVALUE_I sz (Vellvm.Numeric.Integers.repr sz
      (Vellvm.Semantics.Attributes.denote_int_syntax x))), id)

theorem switchTarget_eq (v : dvalue) (dflt : block_id) (dests : List (tint_literal × block_id)) :
    switchTarget v dflt dests = select_switch v dflt (dests.map swElab) := by
  unfold switchTarget
  suffices h : ∀ ds : List (tint_literal × block_id),
      Vellvm.Utils.ListUtil.map_monad
        (fun ((TInt_Literal sz x, id) : tint_literal × block_id) => do
          let s ← coerce_integer_to_int (some sz) (Vellvm.Semantics.Attributes.denote_int_syntax x)
          pure (DVALUE_Base s, id)) ds = (raise_ret (ds.map swElab) : EOU _) by
    rw [h]; rfl
  intro ds
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    obtain ⟨⟨sz, x⟩, id⟩ := d
    simp only [Vellvm.Utils.ListUtil.map_monad, ih]
    rfl

/-- One step of `switchTarget` on an integer selector: the first case is compared with
`Integers.eq`. -/
theorem switchTarget_cons {sz : positive} (x : Vellvm.Numeric.Integers.bit_int sz) (dflt : block_id)
    (lit : int_syntax) (tgt : block_id) (rest : List (tint_literal × block_id)) :
    switchTarget (DVALUE_Base (DVALUE_I sz x)) dflt ((TInt_Literal sz lit, tgt) :: rest) =
      if Vellvm.Numeric.Integers.eq sz x (Vellvm.Numeric.Integers.repr sz
        (Vellvm.Semantics.Attributes.denote_int_syntax lit)) then pure tgt
      else switchTarget (DVALUE_Base (DVALUE_I sz x)) dflt rest := by
  have hsel : ∀ sws, select_switch (DVALUE_Base (DVALUE_I sz x)) dflt
      ((DVALUE_Base (DVALUE_I sz (Vellvm.Numeric.Integers.repr sz
        (Vellvm.Semantics.Attributes.denote_int_syntax lit))), tgt) :: sws) =
      if Vellvm.Numeric.Integers.eq sz x (Vellvm.Numeric.Integers.repr sz
        (Vellvm.Semantics.Attributes.denote_int_syntax lit)) then pure tgt
      else select_switch (DVALUE_Base (DVALUE_I sz x)) dflt sws := by
    intro sws
    simp only [select_switch]
    split
    · rfl
    · rename_i h _; exact absurd rfl h
  rw [switchTarget_eq, switchTarget_eq]
  exact hsel _

/-- **The cases of a `switch`** related by `CasesRel`, on a selector `x`: Vellvm's elaborated
case list `sws` (`switchTarget`'s `map_monad`) exists, and either no case matches on either side
(both take the default) or the first matching case is a related jump on both sides. -/
theorem cases_sim {m : Module} {bs : List VBlock} {w : FnWit} {sc : Equiv.Corr.Scope}
    {src : block_id} {sz : positive} (x : Vellvm.Numeric.Integers.bit_int sz) :
    ∀ {brs : List (tint_literal × block_id)} {cs : List (BitVec sz.toNat × LLVM2Lean.IR.Jump)},
    CasesRel m bs w sc src sz brs cs →
    ∀ dflt : block_id,
      (cs.find? (fun p => p.1 == Equiv.Bridge.Int.toBV sz x) = none ∧
        switchTarget (DVALUE_Base (DVALUE_I sz x)) dflt brs = raise_ret dflt) ∨
      (∃ (tgt : block_id) (p : BitVec sz.toNat × LLVM2Lean.IR.Jump),
        cs.find? (fun p => p.1 == Equiv.Bridge.Int.toBV sz x) = some p ∧ p ∈ cs ∧
        switchTarget (DVALUE_Base (DVALUE_I sz x)) dflt brs = raise_ret tgt ∧
        JumpRel m bs w sc src tgt p.2)
  | _, _, .nil, dflt => .inl ⟨rfl, rfl⟩
  | _, _, @CasesRel.cons _ _ _ _ _ _ lit tgt j rest cs hJ hr, dflt => by
    have hst := switchTarget_cons x dflt lit tgt rest
    rw [hst, case_eq_lit]
    by_cases hc : (Equiv.Corr.litBV sz.toNat lit == Equiv.Bridge.Int.toBV sz x) = true
    · exact .inr ⟨tgt, (Equiv.Corr.litBV sz.toNat lit, j), by simp [List.find?_cons, hc], by simp,
        by simp [hc]; rfl, hJ⟩
    · simp only [Bool.not_eq_true] at hc
      rcases cases_sim x hr dflt with ⟨h1, h2⟩ | ⟨tgt', p, h1, h2, h3, h4⟩
      · exact .inl ⟨by simp [List.find?_cons, hc, h1], by simp [hc, h2]⟩
      · exact .inr ⟨tgt', p, by simp [List.find?_cons, hc, h1], by simp [h2], by simp [hc, h3], h4⟩

/-! ## Undefined behaviour with its message -/

/-- The location prefix of Vellvm's terminator messages. -/
def errLoc (md : List (metadata dtyp)) : string :=
  set_loc (Vellvm.Syntax.AstLib.get_file_info md) ++ Vellvm.Syntax.AstLib.location_error_string md

theorem VRun_term_br_poison' {R O : Type} (r : Runner R O) (iid : instr_id) (dt : dtyp) (op : exp dtyp)
    (b1 b2 : block_id) (md : List (metadata dtyp)) (k : block_id ⊕ dvalue → CFGtop R) (s : FusedS)
    (h : atomVal (locals s) (some dt) op = some (DVALUE_Base DVALUE_Poison)) :
    TauTo (r.run (ITree.bind (denote_terminator ((iid, TERM_Br (dt, op) b1 b2), md)) k) s)
      (raiseUB (errLoc md ++ string% ": Branching on poison.")) := by
  simp only [denote_terminator, ITree.bind_eq, bind_bind]
  exact (VRun_atom r _ _ _ s _ h).trans (.of_eq (TauTo_raiseUB_bind r _ _ _))

theorem VRun_term_switch_poison' {R O : Type} (r : Runner R O) (iid : instr_id) (dt : dtyp) (op : exp dtyp)
    (dflt : block_id) (dests : List (tint_literal × block_id)) (md : List (metadata dtyp))
    (k : block_id ⊕ dvalue → CFGtop R) (s : FusedS)
    (h : atomVal (locals s) (some dt) op = some (DVALUE_Base DVALUE_Poison)) :
    TauTo (r.run (ITree.bind (denote_terminator ((iid, TERM_Switch (dt, op) dflt dests), md)) k) s)
      (raiseUB (errLoc md ++ string% ": Switching on poison.")) := by
  simp only [denote_terminator, ITree.bind_eq, bind_bind]
  have ha := VRun_atom r _ _ (fun x => ITree.bind (if dvalue_is_poison x = true then raiseUB
    (errLoc md ++ string% ": Switching on poison.") else ITree.bind (EOU_to_itree (switchTarget x dflt dests))
      (fun bid => pure (Sum.inl bid))) k) s _ h
  simp only [dvalue_is_poison, ite_true] at ha
  exact ha.trans (.of_eq (TauTo_raiseUB_bind r _ _ _))

theorem VRun_term_unreachable' {R O : Type} (r : Runner R O) (iid : instr_id) (md : List (metadata dtyp))
    (k : block_id ⊕ dvalue → CFGtop R) (s : FusedS) :
    r.run (ITree.bind (denote_terminator ((iid, TERM_Unreachable), md)) k) s =
      raiseUB (errLoc md ++ string% ": IMPOSSIBLE: unreachable in reachable position") := by
  simp only [denote_terminator]
  exact TauTo_raiseUB_bind r _ _ _

theorem asCond_val [Who] (w : Nat) (why : String) (b : BitVec w) :
    (Val.asCond w why (.int w (.val b)) : M (BitVec w)) = pure b := by
  simp [Val.asCond, LLVM2Lean.IR.PVal.getDefined]

theorem asCond_poison [Who] (w : Nat) (why : String) :
    (Val.asCond w why (.int w .poison) : M (BitVec w)) = throw (.ub why) := by
  simp [Val.asCond, LLVM2Lean.IR.PVal.getDefined]; rfl

/-! ## Terminators -/

section Block
variable [Who] {cfg : SemCfg} {m : Module} {call : CallTarget → M Ret} {f : FnId} {fn : Func}

/-- **`term_sim` with the edge**: as `term_sim`, and in the jump case
the edge taken is well formed (`Edge.wf`, one of the terminator's edges), which gives the target's
dominator certificate (`Edge.wf_ok`: the target is not the entry, its idom dominates `lb`). -/
theorem term_sim_edge {ι : PtrMap} {bs : List Equiv.Corr.VBlock} {w : Equiv.Corr.FnWit} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : local_env} {ρ : Env} {src : block_id} {iid : instr_id} {md : List (metadata dtyp)}
    {vt : terminator dtyp} {t : Term} {lb : Label}
    (hE : EnvRel ι sc Γ l ρ) (hT : TermRel m bs w sc src fn.ty.ret vt t)
    (hF : termOkD false vt = true)
    (hφ : ∀ vb ∈ bs, vb.blk_phis.all (fun p => Equiv.Corr.phiOkD p.1.2) = true)
    (hra : fn.retAttrs = {})
    (hw : LLVM2Lean.IR.Term.wf m fn lb Γ t = .ok ()) (o : Orc) (s : St) :
    (∃ (dt : dtyp) (v : dvalue) (x : Val), TyRel dt fn.ty.ret ∧ ValRel ι dt v x ∧
      (∀ {T O : Type} (r : Runner T O) (k : block_id ⊕ dvalue → CFGtop T) (st : FusedS),
        locals st = l →
        TauTo (r.run (ITree.bind (denote_terminator ((iid, vt), md)) k) st) (r.run (k (.inr v)) st)) ∧
      (blockStep (termB cfg m call f fn ρ t)).run o s = (blockStep (leaveB fn ρ (.ret x))).run o s) ∨
    (∃ (msg : string) (why : String),
      (∀ {T O : Type} (r : Runner T O) (k : block_id ⊕ dvalue → CFGtop T) (st : FusedS),
        locals st = l →
        TauTo (r.run (ITree.bind (denote_terminator ((iid, vt), md)) k) st) (raiseUB msg)) ∧
      (blockStep (termB cfg m call f fn ρ t)).run o s = .ret [] (.error (.ub why), s)) ∨
    (∃ (tgt : block_id) (vb : Equiv.Corr.VBlock) (j : LLVM2Lean.IR.Jump) (tb : Block)
        (vs : List (local_id × dvalue)) (ρ' : Env),
      findBlock tgt bs = some vb ∧ w.labels[j.target]? = some tgt ∧ fn.blocks[j.target]? = some tb ∧
      (∀ {T O : Type} (r : Runner T O) (k : block_id ⊕ dvalue → CFGtop T) (st : FusedS),
        locals st = l →
        TauTo (r.run (ITree.bind (denote_terminator ((iid, vt), md)) k) st)
          (r.run (k (.inl tgt)) st)) ∧
      (blockStep (termB cfg m call f fn ρ t)).run o s = .ret [] (.ok (.inl (j.target, ρ')), s) ∧
      phiVals l src vb.blk_phis = some vs ∧
      (Equiv.Corr.PhiParamsRel vb.blk_phis tb.params →
        ((sc.take tb.inherit).filterMap id ++ phiIds vb.blk_phis).Nodup →
        EnvRel ι (sc.take tb.inherit ++ (phiIds vb.blk_phis).map some)
          (Γ.take tb.inherit ++ tb.params.toArray) (addAll l vs) ρ') ∧
      LLVM2Lean.IR.Edge.wf m fn lb ⟨Γ, [], false, j⟩ = .ok ()) := by
  simp only [LLVM2Lean.IR.Term.wf, FVM.FrontendKit.Check.bind_eq_ok,
    LLVM2Lean.IR.Opd.checkAll_eq_ok, FVM.FrontendKit.Check.allOk_eq_ok] at hw
  obtain ⟨hops, -, hedges⟩ := hw
  cases hT with
  | @ret dt e o hty hO =>
    simp only [termOkD, Equiv.Corr.intAtomD, Bool.and_eq_true] at hF
    obtain ⟨sz, rfl⟩ := intTyD_eq hF.1
    obtain ⟨dv, w', hav, hev, hrel⟩ := opd_eval hE hO hF.2
    have hv := hrel fn.ty.ret hty (hops (o, fn.ty.ret) (by simp [LLVM2Lean.IR.Term.opdTys]))
    refine .inl ⟨_, dv, w', hty, hv, fun r k st hst => VRun_term_ret r iid _ e md k st dv (hst ▸ hav), ?_⟩
    have hca : (LLVM2Lean.IR.checkAttrs s!"return value of @{fn.name}" fn.retAttrs w' : M Val) = pure w' := by
      rw [hra]
      rcases ValRel.int_cases hv with ⟨x, -, rfl⟩ | ⟨-, rfl⟩ <;> exact checkAttrs_empty_int _ _ _
    simp only [termB, FVM.blockStep_lift_bind, hev, hca, pure_bind]
  | retVoid h => simp [termOkD] at hF
  | unreachable =>
    exact .inr (.inl ⟨_, "unreachable", fun r k st _ => .of_eq (VRun_term_unreachable' r iid md k st),
      Equiv.Sim.L.blockStep_unreachable ρ s⟩)
  | @br tgt j hJ =>
    have he := hedges ⟨Γ, [], false, j⟩ (by simp [LLVM2Lean.IR.Term.edges])
    obtain ⟨vb, tb, vs, ρ', h1, h2, h3, h4, h5, h6⟩ := jump_sim hE hJ hφ he o s
    exact .inr (.inr ⟨tgt, vb, j, tb, vs, ρ', h1, h2, h3,
      fun r k st _ => .of_eq (VRun_term_br1 r iid tgt md k st), by simpa [termB] using h4, h5, h6, he⟩)
  | @condBr e c b1 b2 j1 j2 hO hJ1 hJ2 =>
    simp only [termOkD, Bool.and_eq_true] at hF
    obtain ⟨dv, w', hav, hev, hrel⟩ := opd_eval hE hO hF.2
    have hv := hrel (.int 1) (TyRel.int .xH) (hops (c, .int 1) (by simp [LLVM2Lean.IR.Term.opdTys]))
    rcases ValRel.int_cases hv with ⟨x, rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨b, hb⟩ : ∃ b : BitVec 1, Equiv.Bridge.Int.toBV .xH x = b := ⟨_, rfl⟩
      have heq : Vellvm.Semantics.VellvmIntegers.equ x Vellvm.Semantics.VellvmIntegers.one = true ↔
          b = 1#1 := by
        show Vellvm.Numeric.Integers.eq _ x (Vellvm.Numeric.Integers.one _) = true ↔ _
        rw [Equiv.Bridge.Int.eq_bits, Equiv.Bridge.Int.toBV_one, hb]; exact beq_iff_eq
      have hV := fun {T O : Type} (r : Runner T O) (k : block_id ⊕ dvalue → CFGtop T) (st : FusedS)
          (hst : locals st = l) => VRun_term_br r iid _ e b1 b2 md k st x (hst ▸ hav)
      have hL : (blockStep (termB cfg m call f fn ρ (.condBr c j1 j2))).run o s =
          (blockStep (if b = 1#1 then jumpB fn ρ [] [] j1
            else jumpB fn ρ [] [] j2 : LLVM2Lean.IR.BMl Ret)).run o s := by
        simp only [termB, FVM.blockStep_lift_bind, hev, pure_bind]
        erw [asCond_val]; rw [hb]; simp only [pure_bind, beq_iff_eq]
      by_cases hc : b = 1#1
      · have he := hedges ⟨Γ, [], false, j1⟩ (by simp [LLVM2Lean.IR.Term.edges])
        obtain ⟨vb, tb, vs, ρ', h1, h2, h3, h4, h5, h6⟩ := jump_sim hE hJ1 hφ he o s
        refine .inr (.inr ⟨b1, vb, j1, tb, vs, ρ', h1, h2, h3, fun r k st hst => ?_, ?_, h5, h6, he⟩)
        · have := hV r k st hst
          split at this
          · exact this
          · rename_i h; exact absurd (heq.2 hc) h
        · rw [hL, if_pos hc]; exact h4
      · have he := hedges ⟨Γ, [], false, j2⟩ (by simp [LLVM2Lean.IR.Term.edges])
        obtain ⟨vb, tb, vs, ρ', h1, h2, h3, h4, h5, h6⟩ := jump_sim hE hJ2 hφ he o s
        refine .inr (.inr ⟨b2, vb, j2, tb, vs, ρ', h1, h2, h3, fun r k st hst => ?_, ?_, h5, h6, he⟩)
        · have := hV r k st hst
          split at this
          · rename_i h; exact absurd (heq.1 h) hc
          · exact this
        · rw [hL, if_neg hc]; exact h4
    · refine .inr (.inl ⟨_, "br on poison",
        fun r k st hst => VRun_term_br_poison' r iid _ e b1 b2 md k st (hst ▸ hav), ?_⟩)
      simp only [termB, FVM.blockStep_lift_bind, hev, pure_bind]
      erw [asCond_poison]; rfl
  | @switch sz e c dflt jd brs cs hO hJd hC =>
    simp only [termOkD, Equiv.Corr.intAtomD, Bool.and_eq_true] at hF
    obtain ⟨dv, w', hav, hev, hrel⟩ := opd_eval hE hO hF.2
    have hv := hrel (.int sz.toNat) (TyRel.int sz)
      (hops (c, .int sz.toNat) (by simp [LLVM2Lean.IR.Term.opdTys]))
    rcases ValRel.int_cases hv with ⟨x, rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hL : ∀ (jj : LLVM2Lean.IR.Jump),
          (cs.find? (fun p => p.1 == Equiv.Bridge.Int.toBV sz x) = none ∧ jj = jd) ∨
          (∃ p, cs.find? (fun p => p.1 == Equiv.Bridge.Int.toBV sz x) = some p ∧ jj = p.2) →
          (blockStep (termB cfg m call f fn ρ (.switch sz.toNat c jd cs))).run o s =
            (blockStep (jumpB fn ρ [] [] jj : LLVM2Lean.IR.BMl Ret)).run o s := by
        intro jj hjj
        simp only [termB, FVM.blockStep_lift_bind, hev, pure_bind]
        erw [asCond_val]; simp only [pure_bind]
        rcases hjj with ⟨hn, rfl⟩ | ⟨p, hs, rfl⟩
        · rw [hn]
        · rw [hs]
      have hV := fun {T O : Type} (r : Runner T O) (k : block_id ⊕ dvalue → CFGtop T) (st : FusedS)
          (hst : locals st = l) (b : block_id)
          (hb : switchTarget (DVALUE_Base (DVALUE_I sz x)) dflt brs = raise_ret b) =>
        VRun_term_switch r iid _ e dflt brs md k st _ b (hst ▸ hav) rfl hb
      rcases cases_sim x hC dflt with ⟨h1, h2⟩ | ⟨tgt, p, h1, hp, h2, hJ⟩
      · have he := hedges ⟨Γ, [], false, jd⟩ (by simp [LLVM2Lean.IR.Term.edges])
        obtain ⟨vb, tb, vs, ρ', g1, g2, g3, g4, g5, g6⟩ := jump_sim hE hJd hφ he o s
        exact .inr (.inr ⟨dflt, vb, jd, tb, vs, ρ', g1, g2, g3, fun r k st hst => hV r k st hst _ h2,
          by rw [hL jd (.inl ⟨h1, rfl⟩)]; exact g4, g5, g6, he⟩)
      · have he := hedges ⟨Γ, [], false, p.2⟩ (by simp [LLVM2Lean.IR.Term.edges]; exact .inr ⟨p.1, hp⟩)
        obtain ⟨vb, tb, vs, ρ', g1, g2, g3, g4, g5, g6⟩ := jump_sim hE hJ hφ he o s
        exact .inr (.inr ⟨tgt, vb, p.2, tb, vs, ρ', g1, g2, g3, fun r k st hst => hV r k st hst _ h2,
          by rw [hL p.2 (.inr ⟨p, h1, rfl⟩)]; exact g4, g5, g6, he⟩)
    · refine .inr (.inl ⟨_, "switch on poison",
        fun r k st hst => VRun_term_switch_poison' r iid _ e dflt brs md k st (hst ▸ hav), ?_⟩)
      simp only [termB, FVM.blockStep_lift_bind, hev, pure_bind]
      erw [asCond_poison]; rfl

theorem term_sim {ι : PtrMap} {bs : List Equiv.Corr.VBlock} {w : Equiv.Corr.FnWit} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : local_env} {ρ : Env} {src : block_id} {iid : instr_id} {md : List (metadata dtyp)}
    {vt : terminator dtyp} {t : Term} {lb : Label}
    (hE : EnvRel ι sc Γ l ρ) (hT : TermRel m bs w sc src fn.ty.ret vt t)
    (hF : termOkD false vt = true)
    (hφ : ∀ vb ∈ bs, vb.blk_phis.all (fun p => Equiv.Corr.phiOkD p.1.2) = true)
    (hra : fn.retAttrs = {})
    (hw : LLVM2Lean.IR.Term.wf m fn lb Γ t = .ok ()) (o : Orc) (s : St) :
    (∃ (dt : dtyp) (v : dvalue) (x : Val), TyRel dt fn.ty.ret ∧ ValRel ι dt v x ∧
      (∀ {T O : Type} (r : Runner T O) (k : block_id ⊕ dvalue → CFGtop T) (st : FusedS),
        locals st = l →
        TauTo (r.run (ITree.bind (denote_terminator ((iid, vt), md)) k) st) (r.run (k (.inr v)) st)) ∧
      (blockStep (termB cfg m call f fn ρ t)).run o s = (blockStep (leaveB fn ρ (.ret x))).run o s) ∨
    (∃ (msg : string) (why : String),
      (∀ {T O : Type} (r : Runner T O) (k : block_id ⊕ dvalue → CFGtop T) (st : FusedS),
        locals st = l →
        TauTo (r.run (ITree.bind (denote_terminator ((iid, vt), md)) k) st) (raiseUB msg)) ∧
      (blockStep (termB cfg m call f fn ρ t)).run o s = .ret [] (.error (.ub why), s)) ∨
    (∃ (tgt : block_id) (vb : Equiv.Corr.VBlock) (j : LLVM2Lean.IR.Jump) (tb : Block)
        (vs : List (local_id × dvalue)) (ρ' : Env),
      findBlock tgt bs = some vb ∧ w.labels[j.target]? = some tgt ∧ fn.blocks[j.target]? = some tb ∧
      (∀ {T O : Type} (r : Runner T O) (k : block_id ⊕ dvalue → CFGtop T) (st : FusedS),
        locals st = l →
        TauTo (r.run (ITree.bind (denote_terminator ((iid, vt), md)) k) st)
          (r.run (k (.inl tgt)) st)) ∧
      (blockStep (termB cfg m call f fn ρ t)).run o s = .ret [] (.ok (.inl (j.target, ρ')), s) ∧
      phiVals l src vb.blk_phis = some vs ∧
      (Equiv.Corr.PhiParamsRel vb.blk_phis tb.params →
        ((sc.take tb.inherit).filterMap id ++ phiIds vb.blk_phis).Nodup →
        EnvRel ι (sc.take tb.inherit ++ (phiIds vb.blk_phis).map some)
          (Γ.take tb.inherit ++ tb.params.toArray) (addAll l vs) ρ')) := by
  rcases term_sim_edge (cfg := cfg) (call := call) (f := f) hE hT hF hφ hra hw o s with h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · obtain ⟨tgt, vb, j, tb, vs, ρ', h1, h2, h3, h4, h5, h6, h7, -⟩ := h
    exact .inr (.inr ⟨tgt, vb, j, tb, vs, ρ', h1, h2, h3, h4, h5, h6, h7⟩)

end Block

/-! ## Examples -/

/-- A `switch i8` with cases `[a → %1, b → %2]` (any literals `a`, `b`) on a selector equal to
`a` jumps to `%1` on Vellvm's side, whatever `b` is. -/
example (a b : int_syntax) :
    switchTarget (DVALUE_Base (DVALUE_I 8 (Vellvm.Numeric.Integers.repr 8
        (Vellvm.Semantics.Attributes.denote_int_syntax a)))) (Anon 0)
      [(TInt_Literal 8 a, Anon 1), (TInt_Literal 8 b, Anon 2)] = raise_ret (Anon 1) := by
  rw [switchTarget_cons, if_pos]
  · rfl
  · rw [Equiv.Bridge.Int.eq_bits]; exact beq_self_eq_true _

end Equiv.Sim.Term
