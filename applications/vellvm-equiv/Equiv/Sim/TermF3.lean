import Equiv.Sim.AtomF3
import Equiv.Corr.FragmentF3
import Equiv.Whole.RelF3

/-!
# The terminator step of F3 (statements)

`InstrF2`'s `const_sim2`, `opd_eval2`, `phis_sim2`, `jump_sim2` and `term_sim_edge2`, with F3's
deciders (`atomD3`, `tyD3`, `phiOkD3`, `termOkD3`) and Vellvm's values over `AtomF3.atomValT3` /
`AtomF3.phiVals3`: F3's `ret` and φ operands may be `ptr` locals, `null` and aggregate literals of
`tyD3` types (with `null` inside). LLVM2Lean evaluates `null` to `.ptr (.val Ptr.null)`, Vellvm to
`Pointer.null = (0, some [])`, related by `PtrRel.null` (`nullBlock 0`).

These are the code-level inputs of `RelF3Lock.atTerm_step3` (case (e) of `blockLockF3_of_sim`):
`ret` of an F3 typed atom, `ret void`, UB (`unreachable`, branch/switch on poison), or a jump along
a well-formed edge with the target's φ values (`phiVals3`) and the new `EnvRel`.

Status: all proved. const_sim3, consts_sim3, zero_rel3, opd_eval3; phis_sim3, jump_sim3,
term_sim_edge3. `term_sim_edge3` takes `hA` (every `PtrRel ι` pointer has an address in
`s.mem`): the `ret` attribute check reads a `ptr` leaf's address (`checkAttrs_run_tyD3`);
`ptrAddr_of_memRel` gives it from `MemRel` and `Mem.Wf.nonnull`.
-/

open ITree Vellvm.Numeric Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents Vellvm.Semantics.EOU
open Vellvm.Semantics.Interfaces.Params
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation
open Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Vellvm.Semantics.Handlers.Memory Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim.VInstr Equiv.Sim.Instr
open Equiv.Bridge (PtrMap TyRel TyRelList ValRel ValRelFields ValRelElts)
open Equiv.Corr (ConstRel ConstsRel OpdRel TermRel PhiArgsRel PhiParamsRel codeSlots phiIds findBlock
  VPhis VBlock FnWit atomD3 atomD3L tyD3 tyD3L phiOkD3 termOkD3)
open Equiv.Sim.AtomF3 (atomValT3 atomValT3L phiVals3)
open LLVM2Lean.IR (Env Ctx Val Opd Term Block Func Module FnId Label Ret MG LHeap Who SemCfg CallTarget
  M St termB leaveB Const)
open FVM (Orc blockStep)

set_option autoImplicit false

namespace Equiv.Sim.TermF3

attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

section Const
variable {H : Type} [LHeap H] [Who]

open Equiv.Sim.InstrF2 (zL zero_int ValRelElts.replicate elts_of_fields fields_length canon_arr repeat_acc_eq atomVal2)
open Vellvm.Utils.ListUtil (map_monad repeat_acc repeat_acc_go)
open Equiv.Corr (atomD ZeroConst)

mutual
/-- `zeroinitializer` at an F3 type (`InstrF2.zero_rel` with `ptr` leaves: Vellvm's default pointer
is `null`, LLVM2Lean's zero leaf `.val Ptr.null`, related by `PtrRel.null`). -/
theorem zero_rel3 {ι : PtrMap} : ∀ {dt : dtyp} {t : LLVM2Lean.IR.Ty}, TyRel dt t → tyD3 dt = true →
    ∃ dv, default_dvalue_of_dtyp dt = raise_ret dv ∧ ValRel ι dt dv (Val.zeroOf t)
  | _, _, .int sz, _ => ⟨_, zero_int sz⟩
  | _, _, .ptr, _ => ⟨_, by rw [default_dvalue_of_dtyp.eq_def]; rfl,
      ValRel.ptr _ _ (Equiv.Bridge.PtrRel.null ι)⟩
  | _, _, .byte _, hd | _, _, .void, hd | _, _, .fp _ _ _, hd => by simp [tyD3] at hd
  | _, _, .struct p dts ts h, hd => by
    cases p
    · obtain ⟨vs, hvs, hr⟩ := zero_relL3 h (by simpa [tyD3] using hd)
      refine ⟨_, by rw [default_dvalue_of_dtyp.eq_def]; simp only [hvs]; rfl, ?_⟩
      exact .struct false dts vs _ hr
    · simp [tyD3] at hd
  | _, _, .arr n dt t h, hd => by
    obtain ⟨dv, hdv, hr⟩ := zero_rel3 (ι := ι) h (by simpa [tyD3] using hd)
    refine ⟨_, by rw [default_dvalue_of_dtyp.eq_def]; simp only [hdv]; rfl, ?_⟩
    rw [repeat_acc_eq, Equiv.Bridge.N_to_nat_safe_eq]; simp only [Val.zeroOf, Val.fill]
    exact .arr n dt t _ _ h (by simp) (ValRelElts.replicate hr _)
  | _, _, .vec n dt t h, hd => by
    cases h with
    | int sz =>
      obtain ⟨hdv, hr⟩ := zero_int (ι := ι) sz
      refine ⟨_, by rw [default_dvalue_of_dtyp.eq_def]; simp only [hdv]; rfl, ?_⟩
      rw [repeat_acc_eq, Equiv.Bridge.N_to_nat_safe_eq]; simp only [Val.zeroOf, Val.fill]
      exact .vec n _ _ _ _ (.int sz) (by simp) (ValRelElts.replicate hr _)
    | _ => simp [tyD3] at hd
theorem zero_relL3 {ι : PtrMap} : ∀ {dts : List dtyp} {ts : List LLVM2Lean.IR.Ty}, TyRelList dts ts →
    tyD3L dts = true →
    ∃ vs, map_monad default_dvalue_of_dtyp dts = raise_ret vs ∧ ValRelFields ι dts vs (Val.fillList zL ts)
  | _, _, .nil, _ => ⟨[], rfl, .nil⟩
  | _, _, .cons h hs, hd => by
    simp only [tyD3L, Bool.and_eq_true] at hd
    obtain ⟨v, hv, hr⟩ := zero_rel3 (ι := ι) h hd.1
    obtain ⟨vs, hvs, hrs⟩ := zero_relL3 (ι := ι) hs hd.2
    refine ⟨v :: vs, by simp only [map_monad, hv, hvs]; rfl, .cons hr hrs⟩
end

mutual
/-- A constant filled with leaves whose pointer has provenance (`zeroinitializer`: `null`; poison)
has no provenance-free pointer (`RelF3.valNoprov`, `LocalsLive`'s (L4)). -/
theorem fill_noprovOf (l : LLVM2Lean.IR.Leaves) (hl : ∀ a r b st, l.ptr ≠ .noprov a r b st) :
    ∀ t : LLVM2Lean.IR.Ty, Equiv.Whole.RelF3.valNoprov (Val.fill l t) = false
  | .void => rfl
  | .int _ => rfl
  | .byte _ => rfl
  | .fp _ => rfl
  | .ptr _ => by
    simp only [Val.fill]
    cases h : l.ptr with
    | noprov a r b st => exact absurd h (hl a r b st)
    | _ => rfl
  | .vec n t => by
    simp only [Val.fill, Equiv.Whole.RelF3.valNoprov]
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, Equiv.Whole.RelF3.valNoprov.valNoprovL, fill_noprovOf l hl t, ih]
  | .arr n t => by
    simp only [Val.fill, Equiv.Whole.RelF3.valNoprov]
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, Equiv.Whole.RelF3.valNoprov.valNoprovL, fill_noprovOf l hl t, ih]
  | .struct _ ts => by
    simp only [Val.fill, Equiv.Whole.RelF3.valNoprov]; exact fillList_noprovOf l hl ts
theorem fillList_noprovOf (l : LLVM2Lean.IR.Leaves) (hl : ∀ a r b st, l.ptr ≠ .noprov a r b st) :
    ∀ ts : List LLVM2Lean.IR.Ty, Equiv.Whole.RelF3.valNoprov.valNoprovL (Val.fillList l ts) = false
  | [] => rfl
  | t :: ts => by
    simp only [Val.fillList, Equiv.Whole.RelF3.valNoprov.valNoprovL, fill_noprovOf l hl t,
      fillList_noprovOf l hl ts, Bool.false_or]
end

mutual
/-- **F3 constants** (`InstrF2.const_sim2` with `atomD3`/`tyD3`): `null` (top-level or inside an
aggregate literal) and `zeroinitializer` at a type with `ptr` leaves are new. -/
theorem const_sim3 {ι : PtrMap} {m : Module} {l : local_env} :
    ∀ {dt : dtyp} {e : exp dtyp} {c : Const}, ConstRel m dt e c → atomD3 e = true → tyD3 dt = true →
    ∃ (dv : dvalue) (w : Val), atomValT3 l (some dt) e = some dv ∧
      (Const.eval c : MG H Val) = pure w ∧ ValRel ι dt dv w ∧ Equiv.Whole.RelF3.valNoprov w = false
  | _, _, _, .int (sz := sz) (x := x), _, _ => by
    refine ⟨_, _, by simp [atomValT3, atomVal2, atomVal]; rfl, by simp [Const.eval]; rfl, ?_, rfl⟩
    have := ValRel.int (ι := ι) sz (Vellvm.Numeric.Integers.repr sz (Vellvm.Semantics.Attributes.denote_int_syntax x))
    rw [Equiv.Bridge.Int.toBV_repr] at this
    exact this
  | _, _, _, .bool (b := b), _, _ => by
    cases b
    · exact ⟨_, _, rfl, by simp [Const.eval]; rfl,
        ValRel.int (ι := ι) .xH Vellvm.Semantics.VellvmIntegers.zero, rfl⟩
    · exact ⟨_, _, rfl, by simp [Const.eval]; rfl,
        ValRel.int (ι := ι) .xH Vellvm.Semantics.VellvmIntegers.one, rfl⟩
  | _, _, _, .undef ht, _, _ =>
    ⟨_, _, by simp [atomValT3, atomVal2, atomVal], by simp [Const.eval],
      Equiv.Ops.ValRel.poisonOfDtyp ht, fill_noprovOf _ (fun _ _ _ _ h => by cases h) _⟩
  | _, _, _, .poison ht, _, _ =>
    ⟨_, _, by simp [atomValT3, atomVal2, atomVal], by simp [Const.eval],
      Equiv.Ops.ValRel.poisonOfDtyp ht, fill_noprovOf _ (fun _ _ _ _ h => by cases h) _⟩
  | _, _, _, .zero ht hz, _, hd => by
    obtain ⟨dv, hdv, hr⟩ := zero_rel3 (ι := ι) ht hd
    refine ⟨dv, _, by simp [atomValT3, atomVal2, hdv], ?_, hr, fill_noprovOf _ (fun _ _ _ _ h => by cases h) _⟩
    cases hz with
    | zero => simp
    | int w => cases ht; simp [Const.eval]; rfl
    | null => cases ht; simp [Const.eval]; rfl
  | _, _, _, .null, _, _ =>
    ⟨_, _, by simp [atomValT3], by simp [Const.eval],
      ValRel.ptr Vellvm.Semantics.Interfaces.Pointer.null _ (Equiv.Bridge.PtrRel.null ι), rfl⟩
  | _, _, _, .struct (dts := dts) (fs := fs) (cs := cs) hdts hcs, ha, hd => by
    obtain ⟨vs, ws, hv, hw, hr, hn⟩ := consts_sim3 (ι := ι) (l := l) hcs (by simpa [atomD3] using ha)
    subst hdts
    refine ⟨canonicalize_agg (DTYPE_Struct false (fs.map Prod.fst)) vs, .agg ws, by simp [atomValT3, hv],
      by simp [Const.eval, hw], ValRel.canonicalize_agg ?_, by simpa [Equiv.Whole.RelF3.valNoprov] using hn⟩
    exact .struct false _ vs ws hr
  | _, _, _, .array (n := n) (de := de) (es := es) ht he hne hl hcs, ha, hd => by
    obtain ⟨vs, ws, hv, hw, hr, hn⟩ := consts_sim3 (ι := ι) (l := l) hcs (by simpa [atomD3] using ha)
    refine ⟨canonicalize_agg (array_typ_of_texps false es) vs, .agg ws, by simp [atomValT3, hv],
      by simp [Const.eval, hw], ?_, by simpa [Equiv.Whole.RelF3.valNoprov] using hn⟩
    have hvl := fields_length hr; simp at hvl
    exact canon_arr hl he hvl (.arr n de _ vs ws ht (by omega) (elts_of_fields hr he))
  | _, _, _, .vector (n := n) (de := de) (es := es) ht he hl hcs, ha, hd => by
    obtain ⟨vs, ws, hv, hw, hr, hn⟩ := consts_sim3 (ι := ι) (l := l) hcs (by simpa [atomD3] using ha)
    refine ⟨canonicalize_agg (array_typ_of_texps true es) vs, .vec ws, by simp [atomValT3, hv],
      by simp [Const.eval, hw], ?_, by simpa [Equiv.Whole.RelF3.valNoprov] using hn⟩
    have hvl := fields_length hr; simp at hvl
    exact canon_arr hl he hvl (.vec n de _ vs ws ht (by omega) (elts_of_fields hr he))
  | _, _, _, .cstring (n := n) (de := de) (es := es) ht he hl hcs, ha, hd => by
    obtain ⟨vs, ws, hv, hw, hr, hn⟩ := consts_sim3 (ι := ι) (l := l) hcs (by simpa [atomD3] using ha)
    refine ⟨DVALUE_Array false vs, .agg ws, by simp [atomValT3, hv], by simp [Const.eval, hw], ?_,
      by simpa [Equiv.Whole.RelF3.valNoprov] using hn⟩
    have hvl := fields_length hr; simp at hvl
    exact .arr n de _ vs ws ht (by omega) (elts_of_fields hr he)
  | _, _, _, .fp .., ha, _ => by simp [atomD3, atomD] at ha
  | _, _, _, .func .., ha, _ => by simp [atomD3, atomD] at ha
  | _, _, _, .global .., ha, _ => by simp [atomD3, atomD] at ha
  | _, _, _, .decl .., ha, _ => by simp [atomD3, atomD] at ha
  | _, _, _, .packedStruct .., ha, _ => by simp [atomD3, atomD] at ha
  | _, _, _, .splat .., ha, _ => by simp [atomD3, atomD] at ha
theorem consts_sim3 {ι : PtrMap} {m : Module} {l : local_env} :
    ∀ {es : List (dtyp × exp dtyp)} {cs : List Const}, ConstsRel m es cs → atomD3L es = true →
    ∃ (vs : List dvalue) (ws : List Val), atomValT3L l es = some vs ∧
      (Const.evalList cs : MG H (List Val)) = pure ws ∧ ValRelFields ι (es.map Prod.fst) vs ws ∧
      Equiv.Whole.RelF3.valNoprov.valNoprovL ws = false
  | _, _, .nil, _ => ⟨[], [], rfl, by simp [Const.evalList], .nil, rfl⟩
  | _, _, .cons hc hcs, ha => by
    simp only [atomD3L, Bool.and_eq_true] at ha
    obtain ⟨v, w, hv, hw, hr, hn⟩ := const_sim3 (ι := ι) (l := l) hc ha.1.2 ha.1.1
    obtain ⟨vs, ws, hvs, hws, hrs, hns⟩ := consts_sim3 (ι := ι) (l := l) hcs ha.2
    exact ⟨v :: vs, w :: ws, by simp [atomValT3L, hv, hvs], by simp [Const.evalList, hw, hws], .cons hr hrs,
      by simp [Equiv.Whole.RelF3.valNoprov.valNoprovL, hn, hns]⟩
end

end Const

section Phi
variable [Who]

/-- **F3 operands** (`InstrF2.opd_eval2` with `atomD3`/`tyD3` and `atomValT3`). -/
theorem opd_eval3 {ι : PtrMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env} {ρ : Env}
    {dt : dtyp} {e : exp dtyp} {o : Opd}
    (hE : EnvRel ι sc Γ l ρ) (hO : OpdRel m sc dt e o) (ha : atomD3 e = true) (hty : tyD3 dt = true) :
    ∃ (dv : dvalue) (w : Val), atomValT3 l (some dt) e = some dv ∧ (Opd.eval ρ o : M Val) = pure w ∧
      (∀ t, TyRel dt t → Opd.HasTy m Γ o t → ValRel ι dt dv w) ∧
      ((∀ u ∈ ρ.toList, Equiv.Whole.RelF3.valNoprov u = false) → Equiv.Whole.RelF3.valNoprov w = false) := by
  cases hO with
  | loc hx =>
    rename_i x lvl
    obtain ⟨dv, w, t', hl, hρ, hΓ, dt', ht', hv⟩ := hE.2.2 lvl x hx
    refine ⟨dv, w, by simp [atomValT3, Equiv.Sim.InstrF2.atomVal2, atomVal, hl], Opd.eval_loc hρ,
      fun t ht hc => ?_, fun hN => hN w (Array.mem_toList_iff.2 (Array.mem_of_getElem? hρ))⟩
    have htt : t' = t := by
      have := hc.2; simp only [hΓ, Option.some.injEq] at this; exact this
    subst htt
    obtain rfl := TyRel.inj ht' ht
    exact hv
  | const hK =>
    obtain ⟨dv, w, h1, h2, h3, h4⟩ := const_sim3 (H := LLVM2Lean.IR.Mem) (ι := ι) (l := l) hK ha hty
    exact ⟨dv, w, h1, by simpa [Opd.eval] using h2, fun _ _ _ => h3, fun _ => h4⟩

/-- **φ-values across a jump, F3** (`InstrF2.phis_sim2` with `phiOkD3` and `phiVals3`). -/
theorem phis_sim3 {ι : PtrMap} {m : Module} {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env} {ρ : Env}
    {src : block_id} (hE : EnvRel ι sc Γ l ρ) :
    ∀ {phis : VPhis} {os : List Opd}, PhiArgsRel m sc src phis os →
    phis.all (fun p => phiOkD3 p.1.2) = true →
    ∃ (vs : List (local_id × dvalue)) (ws : List Val),
      phiVals3 l src phis = some vs ∧ (Opd.evalList ρ os : M (List Val)) = pure ws ∧
      vs.map Prod.fst = phiIds phis ∧ ws.length = os.length ∧ os.length = phis.length ∧
      ((∀ u ∈ ρ.toList, Equiv.Whole.RelF3.valNoprov u = false) →
        ∀ u ∈ ws, Equiv.Whole.RelF3.valNoprov u = false) ∧
      ∀ (ts : List LLVM2Lean.IR.Ty), PhiParamsRel phis ts →
        (∀ p ∈ os.zip ts, Opd.HasTy m Γ p.1 p.2) →
        ∀ (i : Nat) (x : local_id) (v : dvalue) (w : Val) (t : LLVM2Lean.IR.Ty),
          vs[i]? = some (x, v) → ws[i]? = some w → ts[i]? = some t →
          ∃ dt, TyRel dt t ∧ ValRel ι dt v w
  | _, _, .nil, _ => ⟨[], [], rfl, by simp [Opd.evalList], rfl, rfl, rfl, fun _ _ h => by simp at h,
      fun _ _ _ i => by simp⟩
  | _, _, @PhiArgsRel.cons _ _ _ x fm dt ins md e o rest os has ho _ hr, hF => by
    simp only [List.all_cons, Bool.and_eq_true] at hF
    obtain ⟨hF1, hFr⟩ := hF
    simp only [Equiv.Corr.phiOkD3, Bool.and_eq_true, List.all_eq_true] at hF1
    obtain ⟨⟨-, hd⟩, hall⟩ := hF1
    have ha : atomD3 e = true := by
      obtain ⟨⟨b, e'⟩, hm, rfl⟩ := List.mem_map.1 (Equiv.Corr.assoc_mem has)
      exact hall _ hm
    obtain ⟨dv, w, h1, h2, h3, h4⟩ := opd_eval3 hE ho ha hd
    obtain ⟨vs, ws, g1, g2, g3, g4, g5, g7, g6⟩ := phis_sim3 hE hr hFr
    refine ⟨(x, dv) :: vs, w :: ws, ?_, ?_, ?_, by simp [g4], by simp [g5],
      fun hN u hu => ?_, ?_⟩
    · simp [phiVals3, has, h1, g1]
    · simp only [Opd.evalList, List.mapM_cons] at g2 ⊢
      rw [h2, g2]; simp
    · simp [phiIds, g3]
    · rcases List.mem_cons.1 hu with rfl | hu
      · exact h4 hN
      · exact g7 hN u hu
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

end Phi

section Term
variable [Who] {cfg : SemCfg} {m : Module} {call : CallTarget → M Ret} {f : FnId} {fn : Func}

/-- **A jump, F3** (`InstrF2.jump_sim2` with `phiOkD3` and `phiVals3`). -/
theorem jump_sim3 {ι : PtrMap} {fn : Func} {bs : List VBlock} {w : FnWit}
    {sc : Equiv.Corr.Scope} {Γ : Ctx} {l : local_env} {ρ : Env} {src tgt : block_id}
    {j : LLVM2Lean.IR.Jump} {lb : Label}
    (hE : EnvRel ι sc Γ l ρ) (hJ : Equiv.Corr.JumpRel m bs w sc src tgt j)
    (hφ : ∀ vb ∈ bs, vb.blk_phis.all (fun p => phiOkD3 p.1.2) = true)
    (hw : LLVM2Lean.IR.Edge.wf m fn lb ⟨Γ, [], false, j⟩ = .ok ()) (o : Orc) (s : St) :
    ∃ (vb : VBlock) (tb : Block) (vs : List (local_id × dvalue)) (ρ' : Env),
      findBlock tgt bs = some vb ∧ w.labels[j.target]? = some tgt ∧ fn.blocks[j.target]? = some tb ∧
      (blockStep (LLVM2Lean.IR.jumpB fn ρ [] [] j : LLVM2Lean.IR.BMl Ret)).run o s =
        .ret [] (.ok (.inl (j.target, ρ')), s) ∧
      phiVals3 l src vb.blk_phis = some vs ∧
      (PhiParamsRel vb.blk_phis tb.params →
        ((sc.take tb.inherit).filterMap id ++ phiIds vb.blk_phis).Nodup →
        EnvRel ι (sc.take tb.inherit ++ (phiIds vb.blk_phis).map some)
          (Γ.take tb.inherit ++ tb.params.toArray) (addAll l vs) ρ') ∧
      ((∀ u ∈ ρ.toList, Equiv.Whole.RelF3.valNoprov u = false) →
        ∀ u ∈ ρ'.toList, Equiv.Whole.RelF3.valNoprov u = false) := by
  obtain ⟨-, hlab, vb, hfind, hpa⟩ := hJ
  obtain ⟨tb, htb, -, hlen, -, hty, -⟩ := LLVM2Lean.IR.Edge.wf_ok hw
  simp only [List.length_nil, Nat.zero_add, List.drop_zero] at hlen hty
  have hvb : vb ∈ bs := List.mem_of_find?_eq_some hfind
  obtain ⟨vs, ws, g1, g2, g3, g4, g5, g7, g6⟩ := phis_sim3 hE hpa (hφ vb hvb)
  refine ⟨vb, tb, vs, Env.jump ρ tb.inherit ws, hfind, hlab, htb, ?_, g1, fun hpp hN => ?_,
    fun hN u hu => ?_⟩
  · simp only [LLVM2Lean.IR.jumpB, FVM.blockStep_lift_bind, LLVM2Lean.IR.block?_of htb]
    have : ρ ++ ([] : List Val).toArray = ρ := by simp
    simp [this, g2]
  · have hvl : vs.length = vb.blk_phis.length := by
      rw [← List.length_map (f := Prod.fst), g3]; simp [phiIds]
    exact Equiv.Sim.Term.EnvRel.jump hE tb.inherit _ tb.params vs ws g3 (by omega)
      (by rw [Equiv.Sim.Term.PhiParamsRel.length hpp]; omega) (g6 tb.params hpp hty) hN
  · simp only [Env.jump, Array.toList_append, List.mem_append] at hu
    rcases hu with hu | hu
    · simp only [Array.toList_extract, List.drop_zero] at hu
      exact hN u (List.mem_of_mem_take hu)
    · exact g7 hN u (by simpa using hu)

section Helpers
open LLVM2Lean.IR (PPtr checkAttrs checkAttrs_empty_ptr getMem Mem)

/-- **Every pointer related at `μ.ι` has an address** in LLVM2Lean's memory: a mapped allocation's
block exists (`MemRel.mapped`), the null block exists (`Mem.Wf.nonnull`), and a pointer without
provenance is its own address. This discharges `term_sim_edge3`'s `hA` from `R_F3`. -/
theorem ptrAddr_of_memRel {μ : Equiv.Bridge.MemMap} {σ} {m : LLVM2Lean.IR.Mem} (hR : Equiv.Bridge.MemRel μ σ m) (hn : 0 < m.blocks.size)
    {p : Equiv.Bridge.VPtr} {q : PPtr} (h : Equiv.Bridge.PtrRel μ.ι p q) : (q.addr? m).isSome = true := by
  cases h with
  | alloc a aid b base hb =>
    obtain ⟨k, hk⟩ := hR.mapped aid b base hb
    simp [PPtr.addr?, Mem.addrOf, hk]
  | nullBlock a | nullBlockWild a =>
    simp [PPtr.addr?, Mem.addrOf, Mem.meta?, hn]
  | noprovNil | noprovWild => rfl

/-- **The return-attribute check of F3** (`InstrF2.checkAttrs_empty_tyD2` for `tyD3`): with no
attribute, `checkAttrs` leaves an F3 value as it is. Unlike F2 it reads the memory: a `ptr` leaf
(`ValMd.applyLeaf`, `checkAttrs_empty_ptr`) is kept only if it has an address, which `hA` gives for
the pointers that `ValRel` relates; a `ptr` poison stays poison. -/
theorem checkAttrs_run_tyD3 {ι : PtrMap} {dt} {v} {w : Val} (h : ValRel ι dt v w)
    (hd : Equiv.Corr.tyD3 dt = true) (what : String) (o : Orc) (s : St)
    (hA : ∀ p q, Equiv.Bridge.PtrRel ι p q → (q.addr? s.mem).isSome = true) :
    (checkAttrs what {} w : M Val).run o s = .ret [] (.ok w, s) := by
  have hpure : ∀ {w' : Val}, (checkAttrs what {} w' : M Val) = pure w' →
      (checkAttrs what {} w' : M Val).run o s = .ret [] (.ok w', s) := fun e => by rw [e]; rfl
  cases h with
  | int sz x => exact hpure (Equiv.Sim.Term.checkAttrs_empty_int _ _ _)
  | struct => exact hpure (Equiv.Sim.InstrF2.checkAttrs_empty_agg _ _)
  | arr => exact hpure (Equiv.Sim.InstrF2.checkAttrs_empty_agg _ _)
  | ptr p q hp =>
    rw [checkAttrs_empty_ptr, FVM.SemM.run_bind]
    have : (getMem : M Mem).run o s = .ret [] (.ok s.mem, s) := rfl
    rw [this]; simp [hA p q hp]
  | vec n de t vs ws ht hl he =>
    obtain ⟨sz, rfl⟩ : ∃ sz, de = .DTYPE_Base (.DTYPE_I sz) := by
      revert hd; cases de <;> simp [Equiv.Corr.tyD3]
      rename_i b; cases b <;> simp <;> rfl
    exact hpure (Equiv.Sim.InstrF2.checkAttrs_empty_vec _ _ (Equiv.Sim.InstrF2.eltsInt he))
  | poison dt t ht =>
    cases dt with
    | DTYPE_Base b =>
      cases b <;> simp [Equiv.Corr.tyD3] at hd
      · simp [Equiv.Bridge.toTy?] at ht; subst ht
        exact hpure (Equiv.Sim.Term.checkAttrs_empty_int _ _ _)
      · simp [Equiv.Bridge.toTy?] at ht; subst ht
        rw [Val.poisonOf, Val.fill, checkAttrs_empty_ptr, FVM.SemM.run_bind]
        have : (getMem : M Mem).run o s = .ret [] (.ok s.mem, s) := rfl
        rw [this]; simp
    | DTYPE_Array b n de =>
      cases b
      · simp [Equiv.Bridge.toTy?] at ht; obtain ⟨t', -, rfl⟩ := ht
        exact hpure (Equiv.Sim.InstrF2.checkAttrs_empty_agg _ _)
      · obtain ⟨sz, rfl⟩ : ∃ sz, de = .DTYPE_Base (.DTYPE_I sz) := by
          revert hd; cases de <;> simp [Equiv.Corr.tyD3]
          rename_i b; cases b <;> simp <;> rfl
        simp [Equiv.Bridge.toTy?] at ht; subst ht
        apply hpure; apply Equiv.Sim.InstrF2.checkAttrs_empty_vec
        intro w hw
        simp [Val.fill] at hw
        exact ⟨_, _, hw.2⟩
    | DTYPE_Struct pk dts =>
      simp [Equiv.Bridge.toTy?] at ht; obtain ⟨t', -, rfl⟩ := ht
      exact hpure (Equiv.Sim.InstrF2.checkAttrs_empty_agg _ _)
  | _ => simp [Equiv.Corr.tyD3] at hd

end Helpers

omit [Who] in
/-- `InstrF2.VRun_term_ret2` for `atomValT3`. -/
theorem VRun_term_ret3 {R O : Type} (r : Runner R O) (iid : instr_id) (dt : dtyp) (op : exp dtyp)
    (md : List (metadata dtyp)) (k : block_id ⊕ dvalue → CFGtop R) (s : FusedS) (v : dvalue)
    (h : atomValT3 (locals s) (some dt) op = some v) :
    TauTo (r.run (ITree.bind (denote_terminator ((iid, TERM_Ret (dt, op)), md)) k) s) (r.run (k (.inr v)) s) := by
  simp only [denote_terminator, ITree.bind_eq, ITree.pure_eq, bind_bind, bind_ret_l]
  exact Equiv.Sim.AtomF3.VRun_atomT3 r _ _ _ s v h

/-- **Terminators, F3** (`InstrF2.term_sim_edge2` with `termOkD3`, `phiOkD3` and `phiVals3`): `ret`
of an F3 typed atom (`ptr`, `null` included), `ret void`, UB, or a jump along a well-formed edge. -/
theorem term_sim_edge3 {ι : PtrMap} {bs : List VBlock} {w : FnWit} {sc : Equiv.Corr.Scope} {Γ : Ctx}
    {l : local_env} {ρ : Env} {src : block_id} {iid : instr_id} {md : List (metadata dtyp)}
    {vt : terminator dtyp} {t : Term} {lb : Label}
    (hE : EnvRel ι sc Γ l ρ) (hT : TermRel m bs w sc src fn.ty.ret vt t)
    (hF : termOkD3 vt = true)
    (hφ : ∀ vb ∈ bs, vb.blk_phis.all (fun p => phiOkD3 p.1.2) = true)
    (hra : fn.retAttrs = {})
    (hw : LLVM2Lean.IR.Term.wf m fn lb Γ t = .ok ()) (o : Orc) (s : St)
    (hA : ∀ p q, Equiv.Bridge.PtrRel ι p q → (q.addr? s.mem).isSome = true) :
    (∃ (dt : dtyp) (v : dvalue) (x : Val), TyRel dt fn.ty.ret ∧ ValRel ι dt v x ∧
      (∀ {T O : Type} (r : Runner T O) (k : block_id ⊕ dvalue → CFGtop T) (st : FusedS),
        locals st = l →
        TauTo (r.run (ITree.bind (denote_terminator ((iid, vt), md)) k) st) (r.run (k (.inr v)) st)) ∧
      (blockStep (termB cfg m call f fn ρ t)).run o s = (blockStep (leaveB fn ρ (.ret x))).run o s) ∨
    (vt = TERM_Ret_void ∧ fn.ty.ret = .void ∧
      (∀ {T O : Type} (r : Runner T O) (k : block_id ⊕ dvalue → CFGtop T) (st : FusedS),
        TauTo (r.run (ITree.bind (denote_terminator ((iid, vt), md)) k) st)
          (r.run (k (.inr Vellvm.Semantics.Denotation.NONE)) st)) ∧
      t = .ret none) ∨
    (∃ (msg : string) (why : String),
      (∀ {T O : Type} (r : Runner T O) (k : block_id ⊕ dvalue → CFGtop T) (st : FusedS),
        locals st = l →
        TauTo (r.run (ITree.bind (denote_terminator ((iid, vt), md)) k) st) (raiseUB msg)) ∧
      (blockStep (termB cfg m call f fn ρ t)).run o s = .ret [] (.error (.ub why), s)) ∨
    (∃ (tgt : block_id) (vb : VBlock) (j : LLVM2Lean.IR.Jump) (tb : Block)
        (vs : List (local_id × dvalue)) (ρ' : Env),
      findBlock tgt bs = some vb ∧ w.labels[j.target]? = some tgt ∧ fn.blocks[j.target]? = some tb ∧
      (∀ {T O : Type} (r : Runner T O) (k : block_id ⊕ dvalue → CFGtop T) (st : FusedS),
        locals st = l →
        TauTo (r.run (ITree.bind (denote_terminator ((iid, vt), md)) k) st)
          (r.run (k (.inl tgt)) st)) ∧
      (blockStep (termB cfg m call f fn ρ t)).run o s = .ret [] (.ok (.inl (j.target, ρ')), s) ∧
      phiVals3 l src vb.blk_phis = some vs ∧
      (PhiParamsRel vb.blk_phis tb.params →
        ((sc.take tb.inherit).filterMap id ++ phiIds vb.blk_phis).Nodup →
        EnvRel ι (sc.take tb.inherit ++ (phiIds vb.blk_phis).map some)
          (Γ.take tb.inherit ++ tb.params.toArray) (addAll l vs) ρ') ∧
      ((∀ u ∈ ρ.toList, Equiv.Whole.RelF3.valNoprov u = false) →
        ∀ u ∈ ρ'.toList, Equiv.Whole.RelF3.valNoprov u = false) ∧
      LLVM2Lean.IR.Edge.wf m fn lb ⟨Γ, [], false, j⟩ = .ok ()) := by
  simp only [LLVM2Lean.IR.Term.wf, FVM.FrontendKit.Check.bind_eq_ok,
    LLVM2Lean.IR.Opd.checkAll_eq_ok, FVM.FrontendKit.Check.allOk_eq_ok] at hw
  obtain ⟨hops, -, hedges⟩ := hw
  cases hT with
  | @ret dt e op hty hO =>
    simp only [termOkD3, Equiv.Corr.tatomD3, Bool.and_eq_true] at hF
    obtain ⟨dv, w', hav, hev, hrel, -⟩ := opd_eval3 hE hO hF.2 hF.1
    have hv := hrel fn.ty.ret hty (hops (op, fn.ty.ret) (by simp [LLVM2Lean.IR.Term.opdTys]))
    refine .inl ⟨_, dv, w', hty, hv, fun r k st hst => VRun_term_ret3 r iid _ e md k st dv (hst ▸ hav), ?_⟩
    have hca := checkAttrs_run_tyD3 hv hF.1 s!"return value of @{fn.name}" o s hA
    simp only [termB, FVM.blockStep_lift_bind, hev, pure_bind, FVM.SemM.run_bind, hra, hca]
    simp only [FVM.T.ret_bind, FVM.T.prepend_nil]
  | retVoid h =>
    exact .inr (.inl ⟨rfl, h, fun r k st => .of_eq (VRun_term_ret_void r iid md k st), rfl⟩)
  | unreachable =>
    exact .inr (.inr (.inl ⟨_, "unreachable", fun r k st _ => .of_eq (Equiv.Sim.Term.VRun_term_unreachable' r iid md k st),
      Equiv.Sim.L.blockStep_unreachable ρ s⟩))
  | @br tgt j hJ =>
    have he := hedges ⟨Γ, [], false, j⟩ (by simp [LLVM2Lean.IR.Term.edges])
    obtain ⟨vb, tb, vs, ρ', h1, h2, h3, h4, h5, h6, h7⟩ := jump_sim3 hE hJ hφ he o s
    exact .inr (.inr (.inr ⟨tgt, vb, j, tb, vs, ρ', h1, h2, h3,
      fun r k st _ => .of_eq (VRun_term_br1 r iid tgt md k st), by simpa [termB] using h4, h5, h6, h7, he⟩))
  | @condBr e c b1 b2 j1 j2 hO hJ1 hJ2 =>
    simp only [termOkD3, Equiv.Corr.termOkD, Bool.and_eq_true] at hF
    obtain ⟨dv, w', hav, hev, hrel⟩ := Equiv.Sim.Term.opd_eval hE hO hF.2
    have hv := hrel (.int 1) (TyRel.int .xH) (hops (c, .int 1) (by simp [LLVM2Lean.IR.Term.opdTys]))
    rcases Equiv.Sim.Term.ValRel.int_cases hv with ⟨x, rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨b, hb⟩ : ∃ b : BitVec 1, Equiv.Bridge.Int.toBV .xH x = b := ⟨_, rfl⟩
      have heq : Vellvm.Semantics.VellvmIntegers.equ x Vellvm.Semantics.VellvmIntegers.one = true ↔
          b = 1#1 := by
        show Vellvm.Numeric.Integers.eq _ x (Vellvm.Numeric.Integers.one _) = true ↔ _
        rw [Equiv.Bridge.Int.eq_bits, Equiv.Bridge.Int.toBV_one, hb]; exact beq_iff_eq
      have hV := fun {T O : Type} (r : Runner T O) (k : block_id ⊕ dvalue → CFGtop T) (st : FusedS)
          (hst : locals st = l) => VRun_term_br r iid _ e b1 b2 md k st x (hst ▸ hav)
      have hL : (blockStep (termB cfg m call f fn ρ (.condBr c j1 j2))).run o s =
          (blockStep (if b = 1#1 then LLVM2Lean.IR.jumpB fn ρ [] [] j1
            else LLVM2Lean.IR.jumpB fn ρ [] [] j2 : LLVM2Lean.IR.BMl Ret)).run o s := by
        simp only [termB, FVM.blockStep_lift_bind, hev, pure_bind]
        erw [Equiv.Sim.Term.asCond_val]; rw [hb]; simp only [pure_bind, beq_iff_eq]
      by_cases hc : b = 1#1
      · have he := hedges ⟨Γ, [], false, j1⟩ (by simp [LLVM2Lean.IR.Term.edges])
        obtain ⟨vb, tb, vs, ρ', h1, h2, h3, h4, h5, h6, h7⟩ := jump_sim3 hE hJ1 hφ he o s
        refine .inr (.inr (.inr ⟨b1, vb, j1, tb, vs, ρ', h1, h2, h3, fun r k st hst => ?_, ?_, h5, h6, h7, he⟩))
        · have := hV r k st hst
          split at this
          · exact this
          · rename_i h; exact absurd (heq.2 hc) h
        · rw [hL, if_pos hc]; exact h4
      · have he := hedges ⟨Γ, [], false, j2⟩ (by simp [LLVM2Lean.IR.Term.edges])
        obtain ⟨vb, tb, vs, ρ', h1, h2, h3, h4, h5, h6, h7⟩ := jump_sim3 hE hJ2 hφ he o s
        refine .inr (.inr (.inr ⟨b2, vb, j2, tb, vs, ρ', h1, h2, h3, fun r k st hst => ?_, ?_, h5, h6, h7, he⟩))
        · have := hV r k st hst
          split at this
          · rename_i h; exact absurd (heq.1 h) hc
          · exact this
        · rw [hL, if_neg hc]; exact h4
    · refine .inr (.inr (.inl ⟨_, "br on poison",
        fun r k st hst => Equiv.Sim.Term.VRun_term_br_poison' r iid _ e b1 b2 md k st (hst ▸ hav), ?_⟩))
      simp only [termB, FVM.blockStep_lift_bind, hev, pure_bind]
      erw [Equiv.Sim.Term.asCond_poison]; rfl
  | @switch sz e c dflt jd brs cs hO hJd hC =>
    simp only [termOkD3, Equiv.Corr.termOkD, Equiv.Corr.intAtomD, Bool.and_eq_true] at hF
    obtain ⟨dv, w', hav, hev, hrel⟩ := Equiv.Sim.Term.opd_eval hE hO hF.2
    have hv := hrel (.int sz.toNat) (TyRel.int sz)
      (hops (c, .int sz.toNat) (by simp [LLVM2Lean.IR.Term.opdTys]))
    rcases Equiv.Sim.Term.ValRel.int_cases hv with ⟨x, rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hL : ∀ (jj : LLVM2Lean.IR.Jump),
          (cs.find? (fun p => p.1 == Equiv.Bridge.Int.toBV sz x) = none ∧ jj = jd) ∨
          (∃ p, cs.find? (fun p => p.1 == Equiv.Bridge.Int.toBV sz x) = some p ∧ jj = p.2) →
          (blockStep (termB cfg m call f fn ρ (.switch sz.toNat c jd cs))).run o s =
            (blockStep (LLVM2Lean.IR.jumpB fn ρ [] [] jj : LLVM2Lean.IR.BMl Ret)).run o s := by
        intro jj hjj
        simp only [termB, FVM.blockStep_lift_bind, hev, pure_bind]
        erw [Equiv.Sim.Term.asCond_val]; simp only [pure_bind]
        rcases hjj with ⟨hn, rfl⟩ | ⟨p, hs, rfl⟩
        · rw [hn]
        · rw [hs]
      have hV := fun {T O : Type} (r : Runner T O) (k : block_id ⊕ dvalue → CFGtop T) (st : FusedS)
          (hst : locals st = l) (b : block_id)
          (hb : switchTarget (DVALUE_Base (DVALUE_I sz x)) dflt brs = raise_ret b) =>
        VRun_term_switch r iid _ e dflt brs md k st _ b (hst ▸ hav) rfl hb
      rcases Equiv.Sim.Term.cases_sim x hC dflt with ⟨h1, h2⟩ | ⟨tgt, p, h1, hp, h2, hJ⟩
      · have he := hedges ⟨Γ, [], false, jd⟩ (by simp [LLVM2Lean.IR.Term.edges])
        obtain ⟨vb, tb, vs, ρ', g1, g2, g3, g4, g5, g6, g7⟩ := jump_sim3 hE hJd hφ he o s
        exact .inr (.inr (.inr ⟨dflt, vb, jd, tb, vs, ρ', g1, g2, g3, fun r k st hst => hV r k st hst _ h2,
          by rw [hL jd (.inl ⟨h1, rfl⟩)]; exact g4, g5, g6, g7, he⟩))
      · have he := hedges ⟨Γ, [], false, p.2⟩ (by simp [LLVM2Lean.IR.Term.edges]; exact .inr ⟨p.1, hp⟩)
        obtain ⟨vb, tb, vs, ρ', g1, g2, g3, g4, g5, g6, g7⟩ := jump_sim3 hE hJ hφ he o s
        exact .inr (.inr (.inr ⟨tgt, vb, p.2, tb, vs, ρ', g1, g2, g3, fun r k st hst => hV r k st hst _ h2,
          by rw [hL p.2 (.inr ⟨p, h1, rfl⟩)]; exact g4, g5, g6, g7, he⟩))
    · refine .inr (.inr (.inl ⟨_, "switch on poison",
        fun r k st hst => Equiv.Sim.Term.VRun_term_switch_poison' r iid _ e dflt brs md k st (hst ▸ hav), ?_⟩))
      simp only [termB, FVM.blockStep_lift_bind, hev, pure_bind]
      erw [Equiv.Sim.Term.asCond_poison]; rfl

end Term

end Equiv.Sim.TermF3
