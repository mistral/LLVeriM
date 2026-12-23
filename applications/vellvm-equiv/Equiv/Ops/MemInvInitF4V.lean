import Equiv.Ops.MemInvInitF4Defs

/-!
# Vellvm's run to `@main` for F4, cut into memory steps

`vpre_split`: Vellvm's run `VPre q s0` (`build_main_args ["todo"]`, then
`build_global_environment q`) is `build_main_args`' state `a4` (`MemInvVOnlyExamples.a4`) followed
by the declaration slots, the globals' allocations and the globals' initialiser stores
(`MainEntryF4Main.build_env_split`), with the facts of `VSplit`.
-/

namespace Equiv.Ops.MemInvInitF4

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.TopLevel Vellvm.Semantics.InterpretationStack
open Vellvm.Syntax.RawIdMaps Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.Interfaces.Memory Vellvm.Semantics.Handlers.Stack Vellvm.Semantics.Handlers.Local
open Equiv.Bridge Equiv.Ops Equiv.Ops.LiveBound Equiv.Ops.MainEntryF4 Equiv.Ops.MemInvInitMain
open Vellvm.Semantics.Implementations.IPtrInfinite (IPZ IPZTheory)
open Vellvm.Semantics.Implementations.Memory (MemoryModelPrimitivesV)
open LLVM2Lean FVM LLVM2Lean.IR
attribute [local instance] IPZ IPZTheory MemoryModelPrimitivesV

set_option linter.unusedSimpArgs false

/-! ## Determinism of `TauTo` towards a `Ret` (local copy of `Whole.GlueExamples`' `Det`) -/
section Det
variable {E : Type → Type} {A : Type}

theorem ret_inj' {a b : A} (h : (Ret a : itree E A) = Ret b) : a = b := by
  have := congrArg observe h; simpa using this

theorem tau_inj' {t u : itree E A} (h : Tau t = Tau u) : t = u := by
  have := congrArg observe h; simpa using this

theorem tau_ne_ret (t : itree E A) (a : A) : Tau t ≠ Ret a := fun h => by
  have := congrArg observe h; simp at this

theorem TauTo_tau_inv {x t v : itree E A} (h : Equiv.Sim.VInstr.TauTo x v) (hx : x = Tau t) :
    v = Tau t ∨ Equiv.Sim.VInstr.TauTo t v := by
  cases h with
  | refl => exact .inl hx
  | tau h' => exact .inr (tau_inj' hx ▸ h')

theorem TauTo_det {t u v : itree E A} (h1 : Equiv.Sim.VInstr.TauTo t u) (h2 : Equiv.Sim.VInstr.TauTo t v)
    (hu : ∀ w, u ≠ Tau w) (hv : ∀ w, v ≠ Tau w) : u = v := by
  induction h1 with
  | refl t => cases h2 with
    | refl => rfl
    | tau _ => exact absurd rfl (hu _)
  | tau _ ih =>
    rcases TauTo_tau_inv h2 rfl with e | h
    · exact absurd e (hv _)
    · exact ih h hu

theorem TauTo_ret_det {t : itree E A} {a b : A} (h1 : Equiv.Sim.VInstr.TauTo t (Ret a))
    (h2 : Equiv.Sim.VInstr.TauTo t (Ret b)) : a = b :=
  ret_inj' (TauTo_det h1 h2 (fun _ h => tau_ne_ret _ _ h.symm) (fun _ h => tau_ne_ret _ _ h.symm))
end Det

theorem TopRet_det {R : Type} {t : MCFGtop R} {s s1 s2 : FusedS} {x1 x2 : R}
    (h1 : TopRet t s s1 x1) (h2 : TopRet t s s2 x2) : s1 = s2 ∧ x1 = x2 := by
  have := TauTo_ret_det h1 h2
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

/-! ## `build_main_args`' run ends in `a4` -/
section MainArgs
open Vellvm.Semantics.Denotation Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.Handlers.Memory
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Semantics.Interfaces.Sizeof Vellvm.Semantics.Interfaces.Params Vellvm.Semantics.Interfaces.Provenance
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Utils.IntMaps Vellvm.Semantics.Handlers.Global
open Vellvm.Syntax.TypToDtyp Equiv.Sim Equiv.Sim.VInstr Vellvm.Utils.ListUtil Equiv.Sim.VMainF1
open Vellvm.Numeric

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
theorem main_args_a4 : ∃ s1 a, TopRet (build_main_args [string.ofString "todo"] : MCFGtop _)
    (initial_state, ((Build_stack_frame Maps.empty none none, []), Maps.empty)) s1 a ∧
    AInv [] s1 ∧ s1.1 = MemInvVOnlyExamples.a4 := by
  unfold TopRet
  generalize hX : interp_mcfg (build_main_args [string.ofString "todo"] : MCFGtop _) (initial_state, ((Build_stack_frame Maps.empty none none, []), Maps.empty)) = X
  vstepE [allocate_arg, i8_array_of_string, i8] at hX
  generalize hs : ((_, ((_, _), _)) : FusedS) = s0 at hX
  have h40 : s0.1 = MemInvVOnlyExamples.a4 := by subst hs; with_unfolding_all rfl
  subst hX
  refine ⟨s0, ?a, ?h1, ?h3, h40⟩
  case h1 => repeat (first | exact .refl _ | apply TauTo.tau)
  case h3 =>
    subst hs
    refine ⟨⟨⟨_, rfl⟩, rfl, rfl⟩, aidBound_of_list _ (by decide +kernel), ?_, ?_, ?_, ?_⟩
    · intro p hp; cases hp
    · intro x _; rfl
    · intro p hp; cases hp
    · intro p hp; cases hp

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- `build_main_args ["todo"]` returns `main`'s arguments at argv's pointer `(8, some [1])`. -/
theorem main_args_val : ∃ s1, TopRet (build_main_args [string.ofString "todo"] : MCFGtop _)
    (initial_state, ((Build_stack_frame Maps.empty none none, []), Maps.empty)) s1
    (mainArgs (Z.ofInt 8, some [N.ofNat 1])) := by
  unfold TopRet
  generalize hX : interp_mcfg (build_main_args [string.ofString "todo"] : MCFGtop _) (initial_state, ((Build_stack_frame Maps.empty none none, []), Maps.empty)) = X
  vstepE [allocate_arg, i8_array_of_string, i8] at hX
  generalize hs : ((_, ((_, _), _)) : FusedS) = s0 at hX
  generalize ha : ((_ :: _) : List (dtyp × dvalue)) = a at hX
  have hpa : a = mainArgs (Z.ofInt 8, some [N.ofNat 1]) := by subst ha; with_unfolding_all rfl
  subst hX hpa
  exact ⟨s0, by repeat (first | exact .refl _ | apply TauTo.tau)⟩
end MainArgs

/-! ## Reads kept by Vellvm's stores of other allocations -/
section Stores
open Vellvm.Semantics.Implementations.Memory
open Vellvm.Semantics.MemoryBytes (memory_byte)

def RdPres (M M' : @memory Vellvm.Semantics.Implementations.ParamsV.ParamsV) (P : N → Prop) : Prop :=
  ∀ z, (read_byte_raw_mem M' z).map Prod.snd = (read_byte_raw_mem M z).map Prod.snd ∧
    ∀ x, (read_byte_raw_mem M z).map Prod.snd = some (some x) → ¬ P x → read_byte_raw_mem M' z = read_byte_raw_mem M z

theorem RdPres.refl (M) (P : N → Prop) : RdPres M M P := fun _ => ⟨rfl, fun _ _ _ => rfl⟩

theorem RdPres.trans {M M' M'' P} (h1 : RdPres M M' P) (h2 : RdPres M' M'' P) : RdPres M M'' P := by
  intro z
  refine ⟨(h2 z).1.trans (h1 z).1, fun x hx hP => ?_⟩
  rw [(h2 z).2 x ((h1 z).1.trans hx) hP, (h1 z).2 x hx hP]

theorem RdPres.mono {M M'} {P Q : N → Prop} (h : RdPres M M' P) (hPQ : ∀ x, P x → Q x) : RdPres M M' Q :=
  fun z => ⟨(h z).1, fun x hx hQ => (h z).2 x hx (fun hp => hQ (hPQ x hp))⟩

theorem write_byte_pres (s : VState) (a : Z) (w : N) (b : memory_byte) {s' : VState} {u : Unit}
    (h : runMemE (Write_byte (a, some [w]) b) s = .raise_ret (s', u)) :
    RdPres (memV s) (memV s') (· = w) := by
  cases hr : read_byte_raw_mem (memV s) a with
  | none =>
    simp only [read_byte_raw_mem] at hr
    simp [Write_byte, read_byte_raw, read_byte_raw_mem, runMemE, hr,
      Vellvm.Semantics.Interfaces.Memory.get, Bind.bind, pure,
      Vellvm.Semantics.Interfaces.Memory.state_get_memory,
      Vellvm.Semantics.Interfaces.Pointer.ptr_to_int, Vellvm.Semantics.Interfaces.IPtr.to_Z] at h
  | some p =>
    obtain ⟨mb, aid⟩ := p
    simp only [read_byte_raw_mem] at hr
    have hset : ∀ (hok : aid = none ∨ ∃ x, aid = some x ∧ x = w),
        runMemE (Write_byte (a, some [w]) b) s = .raise_ret (VState.setMem s (set_byte_raw_mem (memV s) a (b, aid)), ()) := by
      intro hok
      rcases hok with rfl | ⟨x, rfl, rfl⟩
      · simp [Write_byte, read_byte_raw, set_byte_raw, read_byte_raw_mem, get_mem, upd_mem, app_mem, runMemE, hr,
          Vellvm.Semantics.Interfaces.Memory.get, Vellvm.Semantics.Interfaces.Memory.put, Bind.bind, pure,
          Vellvm.Semantics.Interfaces.Memory.state_get_memory, Vellvm.Semantics.Interfaces.Pointer.ptr_provenance, Vellvm.Semantics.Interfaces.Provenance.access_allowed,
          Vellvm.Semantics.Interfaces.Pointer.ptr_to_int, Vellvm.Semantics.Interfaces.IPtr.to_Z]; rfl
      · exact write_byte_owned s a x b mb hr
    by_cases hok : aid = none ∨ ∃ x, aid = some x ∧ x = w
    · rw [hset hok] at h; cases h
      intro z
      simp only [memV, VState.setMem, read_byte_raw_mem, set_byte_raw_mem, IM_find_add']
      by_cases hz : a = z
      · subst hz
        simp only [if_pos rfl]
        simp only [memV, read_byte_raw_mem] at hr
        rw [hr]
        refine ⟨rfl, fun x hx hP => ?_⟩
        simp at hx; subst hx
        rcases hok with h1 | ⟨y, h1, h2⟩
        · cases h1
        · cases h1; exact absurd h2 hP
      · rw [if_neg hz]; exact ⟨rfl, fun _ _ _ => rfl⟩
    · exfalso
      obtain ⟨x, rfl, hx⟩ : ∃ x, aid = some x ∧ x ≠ w := by
        cases aid with
        | none => exact absurd (.inl rfl) hok
        | some x => exact ⟨x, rfl, fun e => hok (.inr ⟨x, rfl, e⟩)⟩
      obtain ⟨e, he⟩ := write_byte_notOwned s a w b (.inr ⟨mb, x, hr, hx⟩)
      rw [he] at h; cases h

theorem loop_write_pres (w : N)
    (f : VPtr × memory_byte → Vellvm.Semantics.Interfaces.Memory.memM Unit)
    (hf : ∀ x, f x = Write_byte x.1 x.2) :
    ∀ (l : List (VPtr × memory_byte)) (s : VState) {s' : VState} {u : Unit}, (∀ p ∈ l, p.1.2 = some [w]) →
    runMemE (Vellvm.Utils.ListUtil.loop_monad f l) s = .raise_ret (s', u) →
    RdPres (memV s) (memV s') (· = w)
  | [], s, s', u, _, h => by
    simp [Vellvm.Utils.ListUtil.loop_monad, runMemE] at h
    cases h; exact RdPres.refl _ _
  | x :: l, s, s', u, hl, h => by
    simp only [Vellvm.Utils.ListUtil.loop_monad] at h
    change runMemE (Vellvm.Semantics.Interfaces.Memory.memS_bind (f x) _) s = _ at h
    rw [runMemE_bind, hf] at h
    obtain ⟨⟨a, pr⟩, b⟩ := x
    have hpr : pr = some [w] := hl _ List.mem_cons_self
    subst hpr
    cases hw : runMemE (Write_byte (a, some [w]) b) s with
    | raise_ret p =>
      rw [hw] at h
      obtain ⟨s1, u1⟩ := p
      exact (write_byte_pres s a w b hw).trans
        (loop_write_pres w f hf l s1 (fun p hp => hl p (List.mem_cons_of_mem _ hp)) h)
    | _ => rw [hw] at h; cases h

theorem write_bytes_pres (s : VState) (a : Z) (w : N) (bs : List memory_byte) {s' : VState} {u : Unit}
    (h : runMemE (write_bytes (a, some [w]) bs) s = .raise_ret (s', u)) :
    RdPres (memV s) (memV s') (· = w) := by
  simp only [write_bytes, Equiv.Sim.memS_bind_eq, runMemE_bind, runMemE_lift, get_consecutive_ptrs_eq,
    N_length_toNat] at h
  change runMemE _ s = _ at h
  rw [zip_acc_eq] at h
  refine loop_write_pres w _ (fun x => by cases x; rfl) _ s ?_ h
  intro p hp
  have := (List.of_mem_zip hp).1
  simp only [allocPtrs, List.mem_map] at this
  obtain ⟨i, -, e⟩ := this
  rw [← e]

theorem store_pres (s : VState) (dt) (a : Z) (w : N) (v) {s' : VState} {u : Unit}
    (h : runMemE (handle_memoryM (Vellvm.Semantics.LLVMEvents.Store dt (vptr (a, some [w])) v)) s = .raise_ret (s', u)) :
    RdPres (memV s) (memV s') (· = w) := by
  obtain ⟨bs, hw⟩ := runMemE_store_write s dt a w v h
  exact write_bytes_pres s a w bs hw

theorem VStores.pres {σ σ' ws} (h : MainEntryF4.VStores σ ws σ') :
    RdPres (memV σ) (memV σ') (· ∈ ws.map (·.2.1.2)) := by
  induction h with
  | nil => exact RdPres.refl _ _
  | cons dt a aid v hrun _ ih =>
    exact ((store_pres _ dt a aid v hrun).mono (fun x hx => by simp [hx])).trans
      (ih.mono (fun x hx => List.mem_cons_of_mem _ hx))
end Stores

/-! ## Allocation chains -/

theorem VAllocs.split : ∀ {s s' : VState} (a b : List AllocE), VAllocs s (a ++ b) s' →
    ∃ sD, VAllocs s a sD ∧ VAllocs sD b s'
  | s, _, [], _, h => ⟨s, .nil s, h⟩
  | s, s', x :: a, b, h => by
    generalize hl : (x :: a) ++ b = l at h
    cases h with
    | nil => cases hl
    | cons dt n al hv hrun rest =>
      simp only [List.cons_append, List.cons.injEq] at hl
      obtain ⟨rfl, rfl⟩ := hl
      obtain ⟨sD, h1, h2⟩ := VAllocs.split a b rest
      exact ⟨sD, .cons dt n al hv hrun h1, h2⟩

theorem allocStacks_read_out (a : Z) : ∀ (l : List AllocE) (s : VState), (∀ y ∈ l, ¬ y.In a) →
    read_byte_raw_mem (memV (s.allocStacks l)) a = read_byte_raw_mem (memV s) a
  | [], _, _ => rfl
  | x :: l, s, h => by
    show read_byte_raw_mem (memV (VState.allocStacks _ l)) a = _
    rw [allocStacks_read_out a l _ (fun y hy => h y (List.mem_cons_of_mem _ hy))]
    rcases read_allocStack_poison s x a with ⟨hin, -⟩ | ⟨-, e⟩
    · exact absurd hin (h x List.mem_cons_self)
    · exact e

theorem allocStacks_read_aid (a : Z) (mb) (aid : N) : ∀ (l : List AllocE) (s : VState), (∀ y ∈ l, y.1 ≠ aid) →
    read_byte_raw_mem (memV (s.allocStacks l)) a = some (mb, some aid) →
    read_byte_raw_mem (memV s) a = some (mb, some aid)
  | [], _, _, h => h
  | x :: l, s, hl, h => by
    have h1 := allocStacks_read_aid a mb aid l _ (fun y hy => hl y (List.mem_cons_of_mem _ hy)) h
    rcases read_allocStack_poison s x a with ⟨-, e⟩ | ⟨-, e⟩
    · rw [e] at h1; cases h1; exact absurd rfl (hl x List.mem_cons_self)
    · rw [← e]; exact h1

theorem mem_zip_getElem {α β : Type _} (l1 : List α) (l2 : List β) (i : Nat) (h1 : i < l1.length)
    (h2 : i < l2.length) : (l1[i], l2[i]) ∈ l1.zip l2 :=
  List.mem_iff_getElem.2 ⟨i, by simp; omega, by simp⟩

theorem forall2_exists_right {α β} {R : α → β → Prop} {as : List α} {bs : List β}
    (h : Equiv.Corr.Forall2 R as bs) {a : α} (ha : a ∈ as) : ∃ b ∈ bs, R a b := by
  induction h with
  | nil => cases ha
  | cons hr _ ih =>
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨b, hb, hr⟩ := ih ha; exact ⟨b, List.mem_cons_of_mem _ hb, hr⟩

theorem dtyp_eqb_void_of_byteTy {dt : dtyp} (h : Equiv.Ops.LayoutMemTy.byteTy dt = true) :
    dtyp_eqb dt (.DTYPE_Base .DTYPE_Void) = false := by
  unfold dtyp_eqb
  split
  next _ hdt _ => subst hdt; simp [Equiv.Ops.LayoutMemTy.byteTy] at h
  · rfl

/-- **A global of `ModF4.ok` has a non-`void` type**, in either clause (F4's `byteTy`, F5's
`memTyD5`). -/
theorem dtyp_eqb_void_of_ok {gl : List global_id} {g : global dtyp}
    (h : Equiv.Ops.GInitF5.OkF4 g ∨ Equiv.Ops.GInitF5.OkF5 gl g) :
    dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false := by
  rcases h with h | h
  · exact dtyp_eqb_void_of_byteTy h.2
  · exact Equiv.Ops.GInitF5.dtyp_eqb_void_of_memTyD5' h.2

theorem vptr_inj {p1 p2 : VPtr} (h : (some (vptr p1) : Option dvalue) = some (vptr p2)) : p1 = p2 := by
  simp [vptr] at h; exact h

/-- **Vellvm's `build_global_environment q` from a start state `s1`, cut into memory steps**
`VSplitG` from `s1.1`, with every new id above `s1`'s provenance, and the bytes of
`s1`'s ids (at most its provenance) untouched. `s1` is `build_main_args`' state for `@main`
(`vpre_split`) and `interpreter_gen`'s initial state for a call (`vpreC_split`). -/
theorem vpre_splitG {q : mcfg dtyp} {m : Module} (hM : ModF4 q m)
    (hba : mcfg_block_addresses q = []) {s1 s0 : FusedS} (hA : AInv [] s1)
    (h2 : TopRet (build_global_environment q) s1 s0 ())
    (hz1 : read_byte_raw_mem (memV s1.1) (Z.ofInt 0) = none) :
    ∃ sD sA ysD ysG ws, VSplitG q s1.1 s0 sD sA ysD ysG ws ∧
      (∀ y ∈ ysD ++ ysG, s1.1.state_provenance.toNat < y.1.toNat) ∧
      (∀ z mb (aid : N), aid.toNat ≤ s1.1.state_provenance.toNat →
        (read_byte_raw_mem (memV s0.1) z = some (mb, some aid) ↔
          read_byte_raw_mem (memV s1.1) z = some (mb, some aid))) := by
  have hal : ∀ g ∈ q.m_globals, g.g_alias = false := fun g hg => by
    obtain ⟨gl, -, hr⟩ := forall2_exists_right hM.globals hg
    exact hr.2.2.2.1
  have hv : ∀ g ∈ q.m_globals, dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false :=
    fun g hg => dtyp_eqb_void_of_ok (hM.ok g hg)
  obtain ⟨sA, ys, ws, s', hr, hva, htr, -, hvs, hst, hs2, hAI, -⟩ :=
    build_env_split q hba s1 hM.nodup hal hv GInitF4.iniOf (GInitF4.ginit_iniOf hM.globals hM.ok) hA
  obtain ⟨rfl, -⟩ := TopRet_det hr h2
  generalize hLD : declTab (q.m_declarations ++ q.m_definitions.map df_prototype) = LD at htr hAI
  have hlen : ys.length = LD.length + q.m_globals.length := by
    rw [htr.1]; simp [globTab]
  -- every allocation against its table entry
  have hall : ∀ k (hk : k < ys.length) (hk' : k < (LD ++ globTab q.m_globals).length),
      Maps.lookup (LD ++ globTab q.m_globals)[k].1 s'.2.2 = some (vptr (ys[k].2.1, some [ys[k].1])) ∧
      ys[k].2.2 = MainEntryF4.SS (LD ++ globTab q.m_globals)[k].2 ∧ 0 < ys[k].2.1.toInt := by
    intro k hk hk'
    have hm := mem_zip_getElem _ _ k hk' hk
    obtain ⟨e1, e2⟩ := htr.2 _ hm
    rw [hs2]
    refine ⟨e1, e2, ?_⟩
    obtain ⟨ad, aid, hl, hp, -⟩ := hAI.2.2.1 _ (List.getElem_mem hk')
    rw [hs2, e1] at hl
    cases vptr_inj hl; exact hp
  have hglob : ∀ j (hj : j < q.m_globals.length), ∃ y, (ys.drop LD.length)[j]? = some y ∧
      Maps.lookup q.m_globals[j].g_ident s'.2.2 = some (vptr (y.2.1, some [y.1])) ∧
      y.2.2 = MainEntryF4.SS q.m_globals[j].g_typ ∧ 0 < y.2.1.toInt := by
    intro j hj
    have hk : LD.length + j < ys.length := by omega
    have hk' : LD.length + j < (LD ++ globTab q.m_globals).length := by simp [globTab]; omega
    obtain ⟨e1, e2, e3⟩ := hall _ hk hk'
    have hgt : (LD ++ globTab q.m_globals)[LD.length + j] = (q.m_globals[j].g_ident, q.m_globals[j].g_typ) := by
      rw [List.getElem_append_right (by omega)]; simp [globTab]
    rw [hgt] at e1 e2
    refine ⟨ys[LD.length + j], ?_, e1, e2, e3⟩
    rw [List.getElem?_drop, List.getElem?_eq_getElem hk]
  have hsplit : ys = ys.take LD.length ++ ys.drop LD.length := (List.take_append_drop _ _).symm
  obtain ⟨sD, hD, hG⟩ := VAllocs.split _ _ (hsplit ▸ hva)
  have hsp := VAllocs.spec hva
  have hfresh : ∀ y ∈ ys, s1.1.state_provenance.toNat < y.1.toNat := fun y hy => (hsp.1 y hy).1
  have hlenG : (ys.drop LD.length).length = q.m_globals.length := by simp; omega
  have hws : ws = (q.m_globals.zip (ys.drop LD.length)).map fun gy =>
      (gy.1.g_typ, (gy.2.2.1, gy.2.1), (GInitF4.iniOf gy.1).1) := by
    apply List.ext_getElem
    · simp [hst.1, hlenG]
    · intro i h1 h2
      have hi : i < q.m_globals.length := by rw [← hst.1]; exact h1
      obtain ⟨y, hy, e1, -, -⟩ := hglob i hi
      obtain ⟨f1, f2, f3⟩ := hst.2 _ (mem_zip_getElem _ _ i hi h1)
      rw [hs2, f2] at e1
      have hp := vptr_inj e1
      have hyi : (ys.drop LD.length)[i]'(by omega) = y := by
        rw [List.getElem?_eq_getElem (by omega)] at hy; exact Option.some.inj hy
      simp only [List.getElem_map, List.getElem_zip, hyi]
      simp only [Prod.mk.injEq, List.cons.injEq, Option.some.injEq, and_true] at hp
      simp only at f1 f3 ⊢
      rw [← f1, ← f3, ← hp.1, ← hp.2]
  have hwsid : ∀ x ∈ ws.map (·.2.1.2), s1.1.state_provenance.toNat < x.toNat := by
    intro x hx
    rw [hws] at hx
    simp only [List.map_map, List.mem_map, Function.comp_def] at hx
    obtain ⟨gy, hgy, rfl⟩ := hx
    exact hfresh _ (List.mem_of_mem_drop (List.of_mem_zip hgy).2)
  have hpres := VStores.pres hvs
  have hmemA : memV sA.1 = memV (VState.allocStacks s1.1 ys) := by
    show Memory_stack_memory (state_memory_stack sA.1) = _; rw [hsp.2.2.2.2.2]
  refine ⟨sD, sA.1, ys.take LD.length, ys.drop LD.length, ws,
    { allocsD := hD, allocsG := hG, lenG := hlenG, glob := hglob, stores := hvs, ws_eq := hws,
      zero := ?_, single := hAI.1.1,
      lenD := by rw [hLD, List.length_take]; omega }, ?_, ?_⟩
  · have hA0 : read_byte_raw_mem (memV sA.1) (Z.ofInt 0) = none := by
      rw [hmemA, allocStacks_read_out]
      · exact hz1
      · rintro y hy ⟨i, -, e⟩
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
        have hk' : k < (LD ++ globTab q.m_globals).length := by rw [← htr.1]; exact hk
        have hp := (hall k hk hk').2.2
        have := congrArg Z.toInt e
        simp only [Z.toInt_ofInt] at this
        omega
    have hm := (hpres (Z.ofInt 0)).1
    rw [hA0] at hm
    exact Option.map_eq_none_iff.1 hm
  · intro y hy; rw [← hsplit] at hy; exact hfresh y hy
  · intro z mb aid haid
    have hnp : ¬ (aid ∈ ws.map (·.2.1.2)) := fun h => by have := hwsid _ h; omega
    have hny : ∀ y ∈ ys, y.1 ≠ aid := fun y hy e => by have := hfresh y hy; rw [e] at this; omega
    constructor
    · intro h
      have hm := (hpres z).1
      rw [h] at hm
      have e := (hpres z).2 aid hm.symm hnp
      rw [e, hmemA] at h
      exact allocStacks_read_aid z mb aid ys _ hny h
    · intro h
      have hout : read_byte_raw_mem (memV sA.1) z = some (mb, some aid) := by
        rw [hmemA, allocStacks_read_out z ys _ (fun y hy hin => by
          have := hsp.2.2.2.1 y hy z hin; rw [this] at h; cases h)]
        exact h
      show read_byte_raw_mem (memV s'.1) z = _
      rw [(hpres z).2 aid (by rw [hout]; rfl) hnp]; exact hout

/-- **Vellvm's run to `@main`, cut into memory steps** (module docstring): `vpre_splitG` from
`build_main_args`' state `a4`. -/
theorem vpre_split {q : mcfg dtyp} {m : Module} (hM : ModF4 q m)
    (hba : mcfg_block_addresses q = []) {s0 : FusedS} (hV : VPre q s0) :
    ∃ sD sA ysD ysG ws, VSplit q s0 sD sA ysD ysG ws := by
  obtain ⟨s1, a, h1, h2⟩ := hV
  obtain ⟨s1', a', h1', hA, h4⟩ := main_args_a4
  obtain ⟨rfl, -⟩ := TopRet_det h1' h1
  have hz : read_byte_raw_mem (memV s1'.1) (Z.ofInt 0) = none := by
    rw [h4]; exact MemInvInitMain.a4_zero
  obtain ⟨sD, sA, ysD, ysG, ws, hS, hfr, hrd⟩ := vpre_splitG hM hba hA h2 hz
  have hprov : MemInvVOnlyExamples.a4.state_provenance.toNat = 2 := by decide +kernel
  rw [h4] at hS hfr hrd
  refine ⟨sD, sA, ysD, ysG, ws, { toVSplitG := hS, fresh := ?_, args := ?_ }⟩
  · intro y hy; have := hfr y hy; omega
  · intro z mb aid haid
    exact hrd z mb aid (by rcases haid with rfl | rfl <;> rw [hprov] <;> decide)

section Entry
open Vellvm.Numeric Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Denotation Vellvm.Semantics.Handlers.Intrinsics Vellvm.Semantics.Handlers.Memory
open Vellvm.Semantics.Interfaces.Sizeof Vellvm.Semantics.Interfaces.Params Vellvm.Semantics.Interfaces.Provenance
open Vellvm.Semantics.Interfaces.Pointer Vellvm.Utils.IntMaps Vellvm.Semantics.Handlers.Global
open Vellvm.Syntax.TypToDtyp Equiv.Sim Equiv.Sim.VInstr Vellvm.Utils.ListUtil Equiv.Sim.VMainF1

set_option maxRecDepth 20000 in
/-- **`@main`'s entry for F4 modules, in the form `memInv_init_F4_*` consume**:
`MainEntryF4.interpreter_main_entry_F4` with the arguments fixed to argv's pointer
`(8, some [1])` and the entry state `s0` satisfying `VPre q s0` (the `build_main_args` run, then
`build_global_environment`'s). Both come from `interpreter_main_entry_F4_runs` and the determinism
of `TopRet` against `main_args_val`. -/
theorem interpreter_main_entry_F4_pre (prog : ll_toplevel_entities) (q : mcfg dtyp) (df : definition dtyp (cfg dtyp))
  (hq : convert_types (mcfg_of_tle (link PREDEFINED_FUNCTIONS prog)) = q)
  (hba : mcfg_block_addresses q = [])
  (hnd : ((q.m_declarations ++ q.m_definitions.map df_prototype).map dc_name ++ q.m_globals.map (·.g_ident)).Nodup)
  (hni : ∀ d ∈ q.m_definitions, Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name (df_prototype d)) = false)
  (hal : ∀ g ∈ q.m_globals, g.g_alias = false)
  (hv : ∀ g ∈ q.m_globals, dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false)
  (ini : global dtyp → dvalue × List Vellvm.Semantics.MemoryBytes.memory_byte)
  (hgi : ∀ g ∈ q.m_globals, GInit g (ini g).1 (ini g).2)
  (hmain : df ∈ q.m_definitions) (hn : dc_name (df_prototype df) = Name (string.ofString "main")) :
  ∃ (F : IntMap function_denotation) (fv : dvalue) (s0 : FusedS),
   TauTo (interpreter [string.ofString "todo"] prog)
     (ITree.bind (interp_mcfg (denote_mcfg F (DTYPE_Base (DTYPE_I 32)) fv
       (mainArgs (Z.ofInt 8, some [N.ofNat 1]))) s0) mainK)
   ∧ lookup_defn fv F = some (denote_function df) ∧ Vellvm.Semantics.Attributes.check_callee fv = Vellvm.Semantics.EOU.raise_ret ()
   ∧ (∃ f0, s0.1.state_memory_stack.Memory_stack_frame_stack = .Singleton f0) ∧ s0.2.1.2 = []
   ∧ VPre q s0
   ∧ lookup (ptr_to_int null) F = none
   ∧ (∀ d ∈ q.m_definitions, ∃ fv, Maps.lookup (dc_name (df_prototype d)) s0.2.2 = some fv ∧
        lookup_defn fv F = some (denote_function d))
   ∧ (∀ p ∈ Vellvm.Semantics.Libraries.library_functions q.m_declarations, ∃ fv, Maps.lookup p.1 s0.2.2 = some fv ∧
        lookup_defn fv F = some p.2)
   ∧ (∀ d ∈ q.m_declarations, Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name d) = true →
        Maps.lookup (dc_name d) s0.2.2 = none)
   ∧ s0.1.state_memory_stack.Memory_stack_heap = heap_empty ∧ VHeapBytes s0.1
   ∧ AInv (declTab (q.m_declarations ++ q.m_definitions.map df_prototype) ++ globTab q.m_globals) s0
   ∧ (∀ g ∈ q.m_globals, Holds s0 g (ini g).2) := by
  obtain ⟨F, fv, a, s0, h1, h2, h3, h4, h5, -, h7, h8, h9, h10, h11, h12, h13, h14, s1, ra, rb⟩ :=
    interpreter_main_entry_F4_runs prog q df hq hba hnd hni hal hv ini hgi hmain hn
  obtain ⟨s1', ra'⟩ := main_args_val
  obtain ⟨rfl, rfl⟩ := TopRet_det ra' ra
  exact ⟨F, fv, s0, h1, h2, h3, h4, h5, ⟨s1', _, ra, rb⟩, h7, h8, h9, h10, h11, h12, h13, h14⟩

end Entry

end Equiv.Ops.MemInvInitF4
