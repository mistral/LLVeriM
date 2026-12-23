import Equiv.Whole.F6Oracle
import Equiv.Whole.PrefixLockLibCallIo
import Equiv.Whole.PrefixLockLocalsExp
import Equiv.Ops.MemInvInitF4Low
import Equiv.Whole.RunHypF3Reach
import Equiv.Whole.BaFX
import Equiv.Whole.F6Mutations

/-!
# `GenvNeOne` at F6's entry

`F6Oracle.libOk_oracleOf6` takes `GenvNeOne` at every `Entry6` state as an open hypothesis: no
address bound in Vellvm's entry global environment is `1`. Here it is discharged on every `InF6`
program, so `oracleOf6` is a `LibOk` oracle under `AddrAdmissible` and `HeadsEval6` alone
(`libOk_oracleOf6'`).

**Proof.** `VPre q s0` is Vellvm's own run of `build_main_args` and `build_global_environment q`.
`build_main_args` leaves the state `a4`, whose memory has key `8` and whose global environment is
empty (`main_args_a4`). The invariant `Above8 s`, "key `8` is in memory and every pointer bound in
the global environment has an address above `8`", holds there and is kept by:

* each step of `allocate_declarations` and `allocate_globals`: an `alloca` at
  `next_key_with_alignment`, which is above every key (`VMainF1.lt_next_key`), so above `8`; the
  new bytes do not remove key `8` (`read_alloc`). The step's result is pinned by `TopRet_det`
  against the forward run (`TopRet.alloca`/`allocate_global_step`), so the invariant holds along
  *any* returning run (`loop_inv`);
* `allocate_block_addresses`, which is `Ret ()` on F6 (`BaFX.mcfg_ba_FX`);
* `initialize_globals`, which on non-alias globals only reads globals, evaluates constants and
  stores (`NFE`), so it keeps the global environment (`PrefixLockLibCallIo.tg_interp_state`).

The non-alias and non-void premises of the globals come from `fxfr?`'s `globalOk` (`entry_hyps6`).

* **`genvNeOne_of_vpre`**: `InF6 p → VPre (lower p) s0 → GenvNeOne s0`;
* **`libOk_oracleOf6'`**: `libOk_oracleOf6` without its `GenvNeOne` hypothesis.

Rule 6: `genvNeOne_unnamed` (an F6 corpus program with a global, at its real entry state) and the
mutation `not_genvNeOne_one` (an environment binding a pointer at address `1`).
-/

namespace Equiv.Whole.F6OracleGenv

open ITree Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.CFG
open Vellvm.Semantics.DynamicValues Vellvm.Semantics.LLVMEvents
open Vellvm.Semantics.InterpretationStack Vellvm.Semantics.Denotation Vellvm.Semantics.TopLevel
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Vellvm.Semantics.Implementations.Memory Vellvm.Semantics.Interfaces.Memory
open Vellvm.Syntax.RawIdMaps
open Equiv.Ops.MainEntryF4 (TopRet TopRet.ret TopRet.seq TopRet.alloca TopRet.gwrite EntryInv
  EntryInv.allocStack EntryInv.gwrite allocate_global_step allocBind lookup_add_self)
open Equiv.Ops.MemInvInitF4 (VPre TopRet_det main_args_a4 bindAddr lookup_allocBind_self
  lookup_allocBind_ne)
open Equiv.Whole.PrefixLockLocalsTree (NFE NFE.bind)
open Equiv.Whole.PrefixLockLibCallIo (NFMG NFMG.bind nfmg_IH tg_interp_state)
open Equiv.Whole.F6 (GenvNeOne)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

set_option autoImplicit false
set_option linter.unusedSimpArgs false

/-! ## `TopRet` inversion -/

/-- **A returning `bind`** returns through its first half. -/
theorem TopRet.bind_inv {R S : Type} {t : MCFGtop R} {k : R → MCFGtop S} {s s2 : FusedS} {y : S}
    (h : TopRet (ITree.bind t k) s s2 y) : ∃ s1 x, TopRet t s s1 x ∧ TopRet (k x) s1 s2 y := by
  unfold TopRet at h
  have e : interp_mcfg (ITree.bind t k) s =
      ITree.bind (interp_mcfg t s)
        (fun sx => interp_mcfg (k sx.2) sx.1) := by
    simp only [interp_mcfg, Vellvm.Semantics.Handlers.Intrinsics.interp_intrinsics,
      ITree.interp_bind, ITree.interp_state_bind]
  rw [e] at h
  obtain ⟨⟨s1, x⟩, h1, h2⟩ := Equiv.Whole.RunHypF3Reach.TauTo_bind_ret_inv h
  exact ⟨s1, x, h1, h2⟩

/-- **An invariant along any returning `loop_monad` run**, from its preservation by each step's
returning runs. -/
theorem loop_inv {A B : Type} (f : A → MCFGtop B) (I : FusedS → Prop) (P : A → Prop)
    (hstep : ∀ a, P a → ∀ s s' b, I s → TopRet (f a) s s' b → I s') :
    ∀ l : List A, (∀ a ∈ l, P a) → ∀ s s', I s →
      TopRet (Vellvm.Utils.ListUtil.loop_monad f l) s s' () → I s'
  | [], _, s, s', hs, h => by
    simp only [Vellvm.Utils.ListUtil.loop_monad] at h
    obtain ⟨rfl, -⟩ := TopRet_det h (TopRet.ret () s)
    exact hs
  | a :: l, hP, s, s', hs, h => by
    simp only [Vellvm.Utils.ListUtil.loop_monad] at h
    obtain ⟨s1, b, h1, h2⟩ := TopRet.bind_inv h
    exact loop_inv f I P hstep l (fun a' ha' => hP a' (List.mem_cons_of_mem _ ha')) s1 s'
      (hstep a (hP a (List.mem_cons_self ..)) s s1 b hs h1) h2

/-! ## The invariant -/

/-- **Above `8`**: key `8` is in memory (`build_main_args`' first block), and every pointer bound in
the global environment has an address above `8`. -/
def Above8 (s : FusedS) : Prop :=
  read_byte_raw_mem (Equiv.Ops.memV s.1) (Z.ofInt 8) ≠ none ∧
  ∀ k v c aid, Maps.lookup k s.2.2 = some v → Equiv.Whole.RunHypF3.ptrOf v = some (c, aid) →
    8 < c.toInt

/-- **One binding `alloca` keeps `Above8`**: the new block starts above every key, so above `8`. -/
theorem above8_allocBind {s : FusedS} (h : Above8 s) (x : raw_id) (dt : dtyp) :
    Above8 (allocBind s x dt) := by
  refine ⟨?_, ?_⟩
  · have h1 := h.1
    unfold allocBind
    simp only
    rw [Equiv.Ops.MainEntryF4.read_alloc]
    split
    · simp
    · exact h1
  · intro k v c aid hl hp
    by_cases hk : x = k
    · subst hk
      rw [lookup_allocBind_self] at hl
      cases hl
      simp only [Equiv.Whole.RunHypF3.ptrOf, Equiv.Ops.vptr, Equiv.Bridge.VPtr.aid?, Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, -⟩ := hp
      have := Equiv.Sim.VMainF1.lt_next_key (Equiv.Ops.memV s.1)
        (Vellvm.Semantics.Interfaces.Sizeof.dtyp_alignment dt).preferred_alignment (Z.ofInt 8) h.1
      rw [Z.toInt_ofInt] at this
      exact this
    · rw [lookup_allocBind_ne _ _ hk] at hl
      exact h.2 k v c aid hl hp

/-- `EntryInv ∧ Above8`, carried through the allocation loops. -/
def Inv (s : FusedS) : Prop := EntryInv s ∧ Above8 s

theorem inv_allocBind {s : FusedS} (h : Inv s) (x : raw_id) (dt : dtyp) : Inv (allocBind s x dt) :=
  ⟨EntryInv.gwrite (EntryInv.allocStack h.1 _ _ _ _ rfl) _ _, above8_allocBind h.2 x dt⟩

/-- **`allocate_declarations` keeps `Inv`** along any returning run. -/
theorem decls_inv (ds : List (declaration dtyp)) (s s' : FusedS) (hs : Inv s)
    (h : TopRet (allocate_declarations ds) s s' ()) : Inv s' := by
  unfold allocate_declarations at h
  refine loop_inv allocate_declaration Inv (fun _ => True) ?_ ds (fun _ _ => trivial) s s' hs h
  intro d _ s s' b hs h
  unfold allocate_declaration at h
  cases hi : Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic (dc_name d)
  · simp only [hi, Bool.false_eq_true, ite_false] at h
    have hr : TopRet (do let v ← alloca (DTYPE_Base DTYPE_Pointer) 1 none; gwrite (dc_name d) v :
        MCFGtop Unit) s (allocBind s (dc_name d) (DTYPE_Base DTYPE_Pointer)) () :=
      TopRet.seq (TopRet.alloca _ 1 none s rfl) (TopRet.gwrite _ _ _)
    obtain ⟨rfl, -⟩ := TopRet_det h hr
    exact inv_allocBind hs _ _
  · simp only [hi, ite_true] at h
    obtain ⟨rfl, -⟩ := TopRet_det h (TopRet.ret () s)
    exact hs

/-- **`allocate_globals` keeps `Inv`** along any returning run (non-alias, non-void globals). -/
theorem globals_inv (gs : List (global dtyp)) (hal : ∀ g ∈ gs, g.g_alias = false)
    (hv : ∀ g ∈ gs, dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false)
    (s s' : FusedS) (hs : Inv s) (h : TopRet (allocate_globals gs) s s' ()) : Inv s' := by
  unfold allocate_globals at h
  refine loop_inv allocate_global Inv (fun g => g.g_alias = false ∧
    dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false) ?_ gs (fun g hg => ⟨hal g hg, hv g hg⟩)
    s s' hs h
  intro g ⟨ha, hvg⟩ s s' b hs h
  have hr : TopRet (allocate_global g) s (allocBind s g.g_ident g.g_typ) () :=
    (allocate_global_step g s hs.1 ha hvg).1
  obtain ⟨rfl, -⟩ := TopRet_det h hr
  exact inv_allocBind hs _ _

/-! ## `initialize_globals` keeps the global environment -/

/-- An `NFE` tree stays `NFMG` through the intrinsics layer (`nfmg_intr_mrec` without `mrec`). -/
theorem nfmg_intr_of_nfe {X : Type} {t : MCFGtop X} (h : NFE t) :
    NFMG (Vellvm.Semantics.Handlers.Intrinsics.interp_intrinsics t) := by
  induction h with
  | ret r =>
    simp only [Vellvm.Semantics.Handlers.Intrinsics.interp_intrinsics, interp_ret]; exact .ret r
  | tau _ ih =>
    simp only [Vellvm.Semantics.Handlers.Intrinsics.interp_intrinsics, interp_tau] at ih ⊢
    exact .tau ih
  | vis e k he _ ih =>
    simp only [Vellvm.Semantics.Handlers.Intrinsics.interp_intrinsics, interp_vis] at ih ⊢
    exact NFMG.bind (nfmg_IH e he) fun y => .tau (ih y)

/-- A non-alias global's initialiser reads globals, evaluates and stores: `NFE`. -/
theorem nfe_initialize_global (g : global dtyp) (hal : g.g_alias = false) :
    NFE (initialize_global g) := by
  unfold initialize_global
  simp only [hal, Bool.false_eq_true, ite_false]
  refine NFE.bind (Equiv.Whole.PrefixLockLocalsExp.NFE.gread _) fun a => ?_
  split
  · exact NFE.bind (.ret _) fun _ => .vis _ _ rfl fun y => .ret y
  · exact NFE.bind (Equiv.Whole.PrefixLockLocalsExp.NFE.denote_exp _ _) fun _ => .vis _ _ rfl fun y => .ret y

theorem nfe_initialize_globals : (gs : List (global dtyp)) → (∀ g ∈ gs, g.g_alias = false) →
    NFE (initialize_globals gs)
  | [], _ => by
    unfold initialize_globals; simp only [Vellvm.Utils.ListUtil.loop_monad]; exact .ret _
  | g :: gs, hal => by
    have ih := nfe_initialize_globals gs (fun g' hg' => hal g' (List.mem_cons_of_mem _ hg'))
    unfold initialize_globals at ih ⊢
    simp only [Vellvm.Utils.ListUtil.loop_monad]
    exact NFE.bind (nfe_initialize_global g (hal g (List.mem_cons_self ..))) fun _ => ih

/-- **`initialize_globals` keeps the global environment** along any returning run. -/
theorem initialize_globals_genv (gs : List (global dtyp)) (hal : ∀ g ∈ gs, g.g_alias = false)
    {s s' : FusedS} (h : TopRet (initialize_globals gs) s s' ()) : s'.2.2 = s.2.2 :=
  (tg_interp_state (nfmg_intr_of_nfe (nfe_initialize_globals gs hal)) s s' () {}
    (Equiv.Whole.GlueF4.OutTo.of_TauTo h)).2

/-! ## F6's globals: not aliases, not `void` -/

theorem dtyp_eqb_void_of_ne {t : dtyp} (h : t ≠ DTYPE_Base DTYPE_Void) :
    dtyp_eqb t (DTYPE_Base DTYPE_Void) = false := by
  unfold dtyp_eqb
  split <;> simp_all

theorem typ_to_dtyp_ne_void (env : List (ident × typ)) (k : Nat) (t : typ)
    (h : Equiv.FragX.memTyOk k t = true) :
    Vellvm.Syntax.TypToDtyp.typ_to_dtyp env t ≠ DTYPE_Base DTYPE_Void := by
  unfold Equiv.FragX.memTyOk at h
  split at h
  · rw [Equiv.Corr.typ_to_dtyp_I]; simp
  · rw [Equiv.Corr.typ_to_dtyp_VecI]; simp
  · rw [Equiv.Corr.typ_to_dtyp_Array]; simp
  · rw [Equiv.Corr.typ_to_dtyp_Struct]; simp
  · rw [Equiv.Corr.typ_to_dtyp_Pointer]; simp
  · rw [Vellvm.Syntax.TypToDtyp.typ_to_dtyp]; simp [Vellvm.Syntax.TypToDtyp.typ_to_dtyp_base_option]
  · rw [Vellvm.Syntax.TypToDtyp.typ_to_dtyp]; simp [Vellvm.Syntax.TypToDtyp.typ_to_dtyp_base_option]
  · cases h

/-- **F6's lowered globals are not aliases and not `void`** (`fxfr?`'s `globalOk`). -/
theorem entry_hyps6 {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p) :
    (∀ g ∈ (Equiv.Corr.lower p).m_globals, g.g_alias = false) ∧
    (∀ g ∈ (Equiv.Corr.lower p).m_globals, dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false) := by
  have hp' : Equiv.FragX.fxfr? 6 false p = true := hp
  unfold Equiv.FragX.fxfr? at hp'
  simp only [Bool.and_eq_true, List.all_eq_true] at hp'
  obtain ⟨⟨⟨⟨⟨htle, -⟩, -⟩, -⟩, -⟩, -⟩ := hp'
  have key : ∀ g ∈ (Equiv.Corr.lower p).m_globals, g.g_alias = false ∧
      dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false := by
    intro g hg
    rw [Equiv.Whole.BaFX.lower_globals'] at hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    have hok := htle _ (Equiv.Whole.BaFX.mem_globals hg0)
    simp only [Equiv.FragX.tleX, Equiv.Fragment.tleOk, Bool.false_or, Bool.and_eq_true,
      decide_eq_true_eq] at hok
    obtain ⟨-, hok⟩ := hok
    simp only [Equiv.FragX.globalOk, Bool.and_eq_true] at hok
    obtain ⟨⟨⟨⟨⟨ha, -⟩, hmt⟩, -⟩, -⟩, -⟩ := hok
    rcases g0 with ⟨_, t, _, _, _, al, _⟩
    simp only [Bool.not_eq_true'] at ha
    simp only at hmt
    exact ⟨ha, dtyp_eqb_void_of_ne (typ_to_dtyp_ne_void _ 6 t hmt)⟩
  exact ⟨fun g hg => (key g hg).1, fun g hg => (key g hg).2⟩

/-! ## The result -/

theorem above8_a4 : read_byte_raw_mem (Equiv.Ops.memV Equiv.Ops.MemInvVOnlyExamples.a4) (Z.ofInt 8) ≠ none := by
  obtain ⟨mb, hmb⟩ := Equiv.Ops.MemInvInitMain.a4_full1 0 (by omega)
  have e8 : ((Z.ofInt 8).toInt + ((0 : Nat) : Int)) = 8 := by rw [Z.toInt_ofInt]; omega
  rw [e8] at hmb
  intro h
  rw [show read_byte_raw_mem (Equiv.Ops.memV Equiv.Ops.MemInvVOnlyExamples.a4) (Z.ofInt 8) =
    Equiv.Ops.MemInvInitMain.rdA4 (Z.ofInt 8) from rfl, hmb] at h
  cases h

/-- **No entry address is `1`**: on an `InF6` program, every pointer bound in Vellvm's entry global
environment (`VPre`) has an address above `8`. -/
theorem genvNeOne_of_vpre {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p) {s0 : FusedS}
    (hV : VPre (Equiv.Corr.lower p) s0) : GenvNeOne s0 := by
  obtain ⟨hal, hv⟩ := entry_hyps6 hp
  obtain ⟨s1, a, h1, h2⟩ := hV
  obtain ⟨s1', a', h1', hA, h4⟩ := main_args_a4
  obtain ⟨rfl, -⟩ := TopRet_det h1 h1'
  have hI : Inv s1 := by
    refine ⟨hA.1, ?_, ?_⟩
    · rw [h4]; exact above8_a4
    · intro k v c aid hl
      rw [hA.2.2.2.1 k (by simp)] at hl
      cases hl
  have hba := Equiv.Whole.BaFX.mcfg_ba_FX (k := 6) (fr := false) hp
  unfold build_global_environment at h2
  rw [hba] at h2
  obtain ⟨sD, _, hD, h2⟩ := TopRet.bind_inv h2
  obtain ⟨sB, _, hB, h2⟩ := TopRet.bind_inv h2
  obtain ⟨sG, _, hG, h3⟩ := TopRet.bind_inv h2
  have iD := decls_inv _ s1 sD hI hD
  have r0 : TopRet (allocate_block_addresses (List.nodup block_address_eq_dec [])) sD sD () := by
    unfold allocate_block_addresses; simp only [List.nodup, Vellvm.Utils.ListUtil.loop_monad]
    exact TopRet.ret () sD
  obtain ⟨rfl, -⟩ := TopRet_det hB r0
  have iG := globals_inv _ hal hv sB sG iD hG
  have e3 := initialize_globals_genv _ hal h3
  intro k v c aid hl hp
  rw [e3] at hl
  have := iG.2.2 k v c aid hl hp
  omega

/-- **`oracleOf6` is a `LibOk` oracle on `InF6`** under `AddrAdmissible` and `HeadsEval6`:
`libOk_oracleOf6` with its `GenvNeOne` hypothesis discharged (`genvNeOne_of_vpre` at `PinF4`'s
`VPre`). -/
theorem libOk_oracleOf6' {p : Equiv.Fragment.Prog} (hp : Equiv.Fragment.InF6 p)
    (m : LLVM2Lean.IR.Module) (file : String) (hA : Equiv.Whole.F6.AddrAdmissible p)
    (hH : ∀ F x, Equiv.Whole.F6.Reach6 p F x → Equiv.Whole.F6.HeadsEval6 F x) :
    Equiv.Whole.LibOk m file (Equiv.Whole.F6.oracleOf6 p m file) :=
  Equiv.Whole.F6.libOk_oracleOf6 m file hA hH (fun _ he => genvNeOne_of_vpre hp he.2.2.2.2.2.1)

/-! ## Examples (rule 6) -/

/-- **Instance**: `unnamed_ptrtoint.ll` (F6 corpus, one global `@g`) has a real entry state
(`F6Mutations.unnamed_reach_bad`'s `Reach6` position), and it satisfies `GenvNeOne`. -/
theorem genvNeOne_unnamed : ∃ s0, VPre (Equiv.Corr.lower Equiv.Whole.F6Corpus.unnamed_ptrtointP) s0 ∧
    GenvNeOne s0 := by
  obtain ⟨F, x, ⟨fv, a, s0, x0, -, -, -, -, -, -, hP⟩, -⟩ := Equiv.Whole.F6Mutations.unnamed_reach_bad
  exact ⟨s0, hP.1, genvNeOne_of_vpre Equiv.Whole.F6Corpus.inF6_unnamed_ptrtoint hP.1⟩

/-- **Mutation**: an environment binding a pointer at address `1` fails `GenvNeOne`, so the
hypothesis is not vacuous. -/
theorem not_genvNeOne_one (s : FusedS) (k : raw_id) :
    ¬ GenvNeOne (s.1, (s.2.1, Maps.add k (Equiv.Ops.vptr (Z.ofInt 1, some [N.ofNat 1])) s.2.2)) := by
  intro h
  refine h k _ (Z.ofInt 1) (N.ofNat 1) (lookup_add_self _ _ _)
    (by simp [Equiv.Whole.RunHypF3.ptrOf, Equiv.Ops.vptr, Equiv.Bridge.VPtr.aid?]) ?_
  rw [Z.toInt_ofInt]; rfl

end Equiv.Whole.F6OracleGenv
