import Equiv.Whole.EntryF6PtrLeaves

/-!
# F6 entry with pointer globals: the globals' clause and address bound

Two of `initLeaves6_of`'s named premises, for every `InF6` program:

* `globalOkD6` proves `EntryF6Ptr.GlobalOkD6Stmt`: a global of `lower p` is an F5 atom over the
  global names (`LowerF5.atomD5_ft` after `FactsF6.atomX_six`) at an F6 memory type (`memTyD6_ft`,
  `LowerF5.memTyD5_ft` with a `ptr` case).
* `globalsLow6` proves `EntryF6PtrLeaves.GlobalsLow6Stmt`: `lowBoundD (lower p)` is FragX's
  `lowBoundX p` (`lowBoundD_lower6`, through `gcostX_eq6` and `lay_ft6`, which are
  `GcostF5.gcostX_eq`/`lay_ft` with a `ptr` case: 8 bytes aligned 8), so `fxfr?`'s
  `globalsSmallX` gives `globalsSmall`, and `MemInvInitF4.globalsLow_of_small`'s allocation bound
  gives `GlobalsLow`. `globalsLow_of_small` reads `ModF4` only for its alias and `void` facts and
  for `GInit` witnesses; `globalsLow_of_small6` takes these from `InF6` and `GlobInitPtr6`.
-/

namespace Equiv.Whole.EntryF6PtrLow

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.TypToDtyp
open Vellvm.Semantics.Interfaces.Sizeof (pad_to pad_to_align preferred_alignment)
open Vellvm.Semantics.Implementations.Sizeof (Store_size_dtyp Dtyp_alignment)
open Equiv.FragX

open Equiv.Corr.GcostF4 (LayPF int_ft vec_ft pad_to_dvd)
set_option autoImplicit false

section Env
variable (env : List (ident × typ))
local notation "τ" => typ_to_dtyp env

mutual
theorem lay_ft6 : (t : typ) → memTyOk 6 t = true → ∀ sz al, layoutPF t = some (sz, al) →
    LayPF (τ t) sz al ∧ 0 < al ∧ al ∣ sz
  | t, h, sz, al, hl => by
    rcases Equiv.Corr.FactsF6.memTyOk6_cases h with ⟨w, rfl, hw⟩ | ⟨n, w, rfl, -, hw⟩ | ⟨n, u, he, -, hu⟩ |
      ⟨ts, he, -, hts⟩ | ⟨u, rfl⟩ | rfl | rfl
    · rw [Equiv.Corr.typ_to_dtyp_I]
      simp only [layoutPF, hw, ite_true, Option.some.injEq, Prod.mk.injEq] at hl
      obtain ⟨rfl, rfl⟩ := hl
      have hc := Equiv.Ops.LayoutMemTy.bw_cases hw
      exact ⟨int_ft w hw, by omega, Nat.dvd_refl _⟩
    · rw [Equiv.Corr.typ_to_dtyp_VecI]
      simp only [layoutPF] at hl
      split at hl
      · rename_i hb
        simp only [Option.some.injEq, Prod.mk.injEq] at hl
        obtain ⟨rfl, rfl⟩ := hl
        have hpos : 0 < n.toNat * (w.toNat / 8) := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hb; exact hb.1.2
        exact ⟨vec_ft n w hw hb, hpos, Nat.dvd_refl _⟩
      · cases hl
    · subst he; rw [Equiv.Corr.typ_to_dtyp_Array]
      simp only [layoutPF, Option.map_eq_some_iff] at hl
      obtain ⟨⟨sz', al'⟩, hl', he⟩ := hl
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨⟨hs, ha⟩, hpos, hdvd⟩ := lay_ft6 u hu sz' al' hl'
      refine ⟨⟨?_, ?_⟩, hpos, Nat.dvd_trans hdvd (Nat.dvd_mul_left _ _)⟩
      · rw [Store_size_dtyp.eq_def]
        show (n * pad_to (preferred_alignment (Dtyp_alignment (τ u))) (Store_size_dtyp (τ u))).toNat = _
        rw [Vellvm.Semantics.Interfaces.Sizeof.N_toNat_mul', pad_to_dvd (by rw [ha, hs]; exact hdvd), hs]
      · rw [Dtyp_alignment.eq_def]; exact ha
    · subst he; rw [Equiv.Corr.typ_to_dtyp_Struct]
      simp only [layoutPF] at hl
      split at hl
      · rename_i s a hf
        split at hl
        · rename_i hmod
          simp only [Option.some.injEq, Prod.mk.injEq] at hl
          obtain ⟨rfl, rfl⟩ := hl
          obtain ⟨hs, ha, h1⟩ := lay_fields6 ts hts 0 1 0 1 rfl rfl s a hf
          have hpos : 0 < a := by omega
          have hdvd : a ∣ s := Nat.dvd_of_mod_eq_zero (by simpa using hmod)
          have hpa := Vellvm.Semantics.Implementations.Sizeof.preferred_Dtyp_alignment_Struct
            (ts.map τ)
          have ha' : (Vellvm.Semantics.Implementations.Sizeof.max_preferred_dtyp_alignment
              (ts.map τ)).toNat = a := ha
          refine ⟨⟨?_, by rw [hpa]; exact ha'⟩, hpos, hdvd⟩
          have := Equiv.Ops.store_size_struct false (ts.map τ)
          simp only [Bool.false_eq_true, ite_false] at this
          show (Vellvm.Semantics.Interfaces.Sizeof.store_size_dtyp (.DTYPE_Struct false (ts.map τ))).toNat = _
          rw [this, pad_to_dvd]
          · exact hs
          · show (Vellvm.Semantics.Implementations.Sizeof.max_preferred_dtyp_alignment
              (ts.map τ)).toNat ∣ _
            rw [ha', hs]; exact hdvd
        · cases hl
      · cases hl
    · rw [Equiv.Corr.typ_to_dtyp_Pointer]
      simp only [layoutPF, Option.some.injEq, Prod.mk.injEq] at hl
      obtain ⟨rfl, rfl⟩ := hl
      refine ⟨⟨?_, ?_⟩, by decide, Nat.dvd_refl _⟩
      · rw [Store_size_dtyp.eq_def]; decide
      · rw [Dtyp_alignment.eq_def]; decide
    · rw [Equiv.Corr.LowerF3.typ_to_dtyp_FP env]
      simp only [layoutPF, Option.some.injEq, Prod.mk.injEq] at hl
      obtain ⟨rfl, rfl⟩ := hl
      refine ⟨⟨?_, ?_⟩, by decide, Nat.dvd_refl _⟩
      · rw [Store_size_dtyp.eq_def]; decide
      · rw [Dtyp_alignment.eq_def]; decide
    · rw [Equiv.Corr.LowerF3.typ_to_dtyp_FP env]
      simp only [layoutPF, Option.some.injEq, Prod.mk.injEq] at hl
      obtain ⟨rfl, rfl⟩ := hl
      refine ⟨⟨?_, ?_⟩, by decide, Nat.dvd_refl _⟩
      · rw [Store_size_dtyp.eq_def]; decide
      · rw [Dtyp_alignment.eq_def]; decide
termination_by t => sizeOf t
decreasing_by all_goals (subst_vars; simp_wf; try omega)

/-- The struct fold: from offset `o` (`off`) and running maximum `m` (`mx`), `layoutFields`' end
offset and alignment are Vellvm's `vEnd` and maximum of preferred alignments. -/
theorem lay_fields6 : (ts : List typ) → memTyOkL 6 ts = true → ∀ (off mx : Nat) (o m : N),
    o.toNat = off → m.toNat = mx → ∀ s a, layoutFields ts off mx = some (s, a) →
    (Equiv.Ops.vEnd false (ts.map τ) o).toNat = s ∧
    (List.foldl (fun acc d => N.max acc (preferred_alignment (Dtyp_alignment d))) m
      (ts.map τ)).toNat = a ∧ mx ≤ a
  | [], _, off, mx, o, m, ho, hm, s, a, hl => by
    simp only [layoutFields, Option.some.injEq, Prod.mk.injEq] at hl
    obtain ⟨rfl, rfl⟩ := hl
    exact ⟨ho, hm, Nat.le_refl _⟩
  | t :: ts, h, off, mx, o, m, ho, hm, s, a, hl => by
    simp only [memTyOkL, Bool.and_eq_true] at h
    rw [layoutFields] at hl
    split at hl
    · rename_i sz al hlt
      split at hl
      · cases hl
      · rename_i hc
        simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hc
        obtain ⟨⟨hs, ha⟩, hpos, hdvd⟩ := lay_ft6 t h.1 sz al hlt
        have hoal : (pad_to (preferred_alignment (Dtyp_alignment (τ t))) o).toNat = off := by
          rw [pad_to_dvd (by rw [ha, ho]; exact Nat.dvd_of_mod_eq_zero hc.2), ho]
        have hsz : (pad_to (preferred_alignment (Dtyp_alignment (τ t))) (Store_size_dtyp (τ t))).toNat
            = sz := by
          rw [pad_to_dvd (by rw [ha, hs]; exact hdvd), hs]
        obtain ⟨h1, h2, h3⟩ := lay_fields6 ts h.2 (off + sz) (max mx al)
          (pad_to (preferred_alignment (Dtyp_alignment (τ t))) o +
            pad_to (preferred_alignment (Dtyp_alignment (τ t))) (Store_size_dtyp (τ t)))
          (N.max m (preferred_alignment (Dtyp_alignment (τ t))))
          (by rw [Vellvm.Semantics.Interfaces.Sizeof.N_toNat_add', hoal, hsz])
          (by rw [Vellvm.Semantics.Interfaces.Sizeof.N_toNat_max, hm, ha]) s a hl
        refine ⟨h1, h2, by omega⟩
    · cases hl
termination_by ts => sizeOf ts
decreasing_by all_goals (simp_wf; omega)
end

/-- **`gcostX` is the summand of `lowBoundD`** on a global type of F6 (`memTyOk 6`, `padFree`). -/
theorem gcostX_eq6 (t : typ) (h : memTyOk 6 t = true) (hp : padFree t = true) :
    gcostX t = (preferred_alignment (Dtyp_alignment (τ t))).toNat + (Store_size_dtyp (τ t)).toNat := by
  unfold padFree at hp
  obtain ⟨⟨sz, al⟩, hl⟩ := Option.isSome_iff_exists.1 hp
  obtain ⟨⟨hs, ha⟩, -⟩ := lay_ft6 env t h sz al hl
  unfold gcostX; rw [hl, hs, ha]

mutual
/-- `memTyOk 6` lowers to `memTyD6` (`LowerF5.memTyD5_ft` with a `ptr` case). -/
theorem memTyD6_ft : (t : typ) → memTyOk 6 t = true → Equiv.Whole.EntryF6Defs.memTyD6 (τ t) = true
  | t, h => by
    rcases Equiv.Corr.FactsF6.memTyOk6_cases h with ⟨sz, rfl, hb⟩ | ⟨n, sz, rfl, hn, hb⟩ |
      ⟨n, u, he, hn, hu⟩ | ⟨ts, he, hne, hts⟩ | ⟨u, rfl⟩ | rfl | rfl
    · rw [Equiv.Corr.typ_to_dtyp_I]; exact hb
    · rw [Equiv.Corr.typ_to_dtyp_VecI]; simp [Equiv.Whole.EntryF6Defs.memTyD6, hn, hb]
    · subst he; rw [Equiv.Corr.typ_to_dtyp_Array]
      simp only [Equiv.Whole.EntryF6Defs.memTyD6, Bool.and_eq_true, bne_iff_ne, ne_eq]
      exact ⟨hn, memTyD6_ft u hu⟩
    · subst he; rw [Equiv.Corr.typ_to_dtyp_Struct]
      simp only [Equiv.Whole.EntryF6Defs.memTyD6, Bool.and_eq_true, Bool.not_eq_true',
        List.isEmpty_eq_false_iff, ne_eq, List.map_eq_nil_iff]
      exact ⟨hne, memTyD6L_ft ts hts⟩
    · rw [Equiv.Corr.typ_to_dtyp_Pointer]; rfl
    · rw [Equiv.Corr.LowerF3.typ_to_dtyp_FP]; rfl
    · rw [Equiv.Corr.LowerF3.typ_to_dtyp_FP]; rfl
termination_by t => sizeOf t
decreasing_by all_goals (subst_vars; simp_wf; try omega)
/-- `memTyD6_ft` over a list. -/
theorem memTyD6L_ft : (ts : List typ) → memTyOkL 6 ts = true →
    Equiv.Whole.EntryF6Defs.memTyD6L (ts.map τ) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [memTyOkL, Bool.and_eq_true] at h
    simp only [List.map_cons, Equiv.Whole.EntryF6Defs.memTyD6L, Bool.and_eq_true]
    exact ⟨memTyD6_ft t h.1, memTyD6L_ft ts h.2⟩
termination_by ts => sizeOf ts
decreasing_by all_goals (simp_wf; omega)
end

end Env

open Equiv.Corr (lower)
open Equiv.Fragment (InF6)

/-- `globalOk 6` of every global of an `InF6` program. -/
theorem globalOk6_of_F6 {p : Equiv.Fragment.Prog} (hp : InF6 p) :
    ∀ g ∈ globals p, globalOk 6 ((globals p).map (·.g_ident)) g = true := by
  intro g hg
  have h := hp
  unfold InF6 f6? f6fr? fxfr? at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  have hgo := h.1.1.1.1.1 _ (Equiv.Corr.LowerF4.mem_globals hg)
  simpa [tleX, Equiv.Fragment.tleOk] using hgo

/-- **`GlobalOkD6Stmt`**: a global of `lower p` is an F5 atom over the global names at an F6
memory type. -/
theorem globalOkD6 : Equiv.Whole.EntryF6Ptr.GlobalOkD6Stmt := by
  intro p hp g hg
  have hgl := Equiv.Corr.LowerF4.globNamesD_lower p
  unfold Equiv.Corr.globNamesD at hgl
  rw [hgl]
  rw [Equiv.Corr.LowerF4.lower_globals'] at hg
  obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
  have hok := globalOk6_of_F6 hp g0 hg0
  rcases g0 with ⟨gid, gt, gc, ge, gext, galias, gann⟩
  simp only [globalOk, Bool.and_eq_true, Bool.not_eq_true'] at hok
  obtain ⟨⟨⟨⟨⟨-, -⟩, hmem⟩, -⟩, he⟩, -⟩ := hok
  refine ⟨fun e he' => ?_, ?_⟩
  · cases ge with
    | none => simp at he
    | some e0 =>
      simp only [Vellvm.Syntax.Traversal.tfmap] at he'
      cases he'
      exact Equiv.Corr.LowerF5.atomD5_ft _ _ e0 (Equiv.Corr.FactsF6.atomX_six _ e0 he)
  · exact memTyD6_ft _ gt hmem

/-- The module-size bound of the lowered module is FragX's, computed on the source, at F6
(`LowerF5.lowBoundD_lower5` through `gcostX_eq6`). -/
theorem lowBoundD_lower6 (p : Equiv.Fragment.Prog)
    (hgl : ∀ g ∈ globals p, memTyOk 6 g.g_typ = true ∧ padFree g.g_typ = true) :
    Equiv.Corr.lowBoundD (lower p) = lowBoundX p := by
  unfold Equiv.Corr.lowBoundD lowBoundX
  have hslots : (((lower p).m_declarations ++ (lower p).m_definitions.map df_prototype).filter
      fun d => !Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic d.dc_name).length =
      (((decls p).map (·.dc_name) ++ Equiv.Fragment.defNames p).filter
        fun n => !Vellvm.Semantics.IntrinsicsDefinitions.is_intrinsic n).length := by
    have e : (decls p).map (·.dc_name) ++ Equiv.Fragment.defNames p =
        ((lower p).m_declarations ++ (lower p).m_definitions.map df_prototype).map (·.dc_name) := by
      rw [List.map_append, ← Equiv.Corr.LowerF4.declNamesD_lower, ← Equiv.Corr.Lower.defNamesD_lower,
        List.map_map]; rfl
    rw [e, List.filter_map, List.length_map]; rfl
  rw [hslots, Equiv.Corr.LowerF4.lower_globals', List.map_map]
  congr 2
  apply List.map_congr_left
  intro g hg
  obtain ⟨hm, hp⟩ := hgl g hg
  rw [gcostX_eq6 _ g.g_typ hm hp]
  rcases g with ⟨gid, gt, gc, ge, gext, galias, gann⟩
  rfl

/-- **`globalsSmall` of an F6 program** (`EntryF6.globalsSmallD_of_F6` without `NoPtrGlob6`). -/
theorem globalsSmall_of_F6 {p : Equiv.Fragment.Prog} (hp : InF6 p) (hne : (lower p).m_globals ≠ []) :
    Equiv.Ops.MemInvInitF4.globalsSmall (lower p) = true := by
  have hp' := hp
  unfold InF6 f6? f6fr? fxfr? at hp'
  simp only [Bool.and_eq_true] at hp'
  have hgs := hp'.2.1
  have hb := lowBoundD_lower6 p (fun g hg => by
    have := globalOk6_of_F6 hp g hg
    simp only [globalOk, Bool.and_eq_true] at this
    exact ⟨this.1.1.1.2, this.1.1.2⟩)
  have hD : Equiv.Corr.globalsSmallD (lower p) = true := by
    unfold globalsSmallX at hgs
    unfold Equiv.Corr.globalsSmallD
    rw [hb, Equiv.Corr.LowerF4.lower_globals']
    simpa [List.isEmpty_iff] using hgs
  exact Equiv.Corr.globalsSmall_of_globalsSmallD hD hne

section Low
open ITree Vellvm.Syntax.CFG Vellvm.Semantics.DynamicValues Vellvm.Semantics.TopLevel
open Vellvm.Semantics.InterpretationStack Vellvm.Syntax.RawIdMaps
open Equiv.Ops.MainEntryF4 Equiv.Ops.MemInvInitF4 Equiv.Ops.MemInvInitMain
open Equiv.Whole.EntryF6Defs
attribute [local instance] Vellvm.Semantics.Implementations.IPtrInfinite.IPZ
  Vellvm.Semantics.Implementations.IPtrInfinite.IPZTheory
  Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-- **`MemInvInitF4.globalsLow_of_small` without `ModF4`**: its three facts (distinct names, no
alias, no `void` global) and `GlobInitPtr6` for the initialiser run (`globals_init_run6`). -/
theorem globalsLow_of_small6 {q : mcfg dtyp}
    (hnd : ((q.m_declarations ++ q.m_definitions.map df_prototype).map dc_name ++
      q.m_globals.map (·.g_ident)).Nodup)
    (hal : ∀ g ∈ q.m_globals, g.g_alias = false)
    (hv : ∀ g ∈ q.m_globals, dtyp_eqb g.g_typ (.DTYPE_Base .DTYPE_Void) = false)
    (hgi : GlobInitPtr6 q)
    (hba : mcfg_block_addresses q = []) {s0 : FusedS} (hV : VPre q s0)
    (hs : globalsSmall q = true) : GlobalsLow q s0.2.2 := by
  obtain ⟨s1, a, h1, h2⟩ := hV
  obtain ⟨s1', a', h1', hA, h4⟩ := Equiv.Ops.MemInvInitF4.main_args_a4
  obtain ⟨rfl, -⟩ := TopRet_det h1 h1'
  have hsub : ((declTab (q.m_declarations ++ q.m_definitions.map df_prototype)).map Prod.fst).Sublist
      ((q.m_declarations ++ q.m_definitions.map df_prototype).map dc_name) := by
    simp only [declTab, List.map_map, Function.comp_def]
    exact (List.filter_sublist).map _
  have hnd2 : ((declTab (q.m_declarations ++ q.m_definitions.map df_prototype)).map Prod.fst ++
      q.m_globals.map (·.g_ident)).Nodup :=
    hnd.sublist (hsub.append (List.Sublist.refl _))
  have hk0 : KeysBelow (Equiv.Ops.memV s1.1) 21 := by rw [h4]; exact a4_keys
  obtain ⟨sD, rD, hD, kD⟩ := decls_low _ [] s1 hA
    (by simpa using hnd2.sublist (List.sublist_append_left _ _)) 21 (by omega) hk0
  obtain ⟨sG, rG, hG, -, lG⟩ := globals_low q.m_globals _ sD hD hal hv (by simpa using hnd2) _ (by omega) kD
  obtain ⟨s3, r3, -, e3, -⟩ := Equiv.Whole.EntryF6PtrA.globals_init_run6 q.m_globals _ sG hG (by simp) hal
    (hnd2.sublist (List.sublist_append_right _ _)) (iniOf6 sG.2.2)
    (hgi _ (Equiv.Whole.EntryF6PtrA.genvBindsG_of_AInv hG (by simp)))
  have hr : TopRet (build_global_environment q) s1 s3 () := by
    unfold build_global_environment
    rw [hba]
    have r0 : TopRet (allocate_block_addresses (List.nodup block_address_eq_dec [])) sD sD () := by
      unfold allocate_block_addresses; simp only [List.nodup, Vellvm.Utils.ListUtil.loop_monad]
      exact TopRet.ret () sD
    exact TopRet.seq rD (TopRet.seq r0 (TopRet.seq rG r3))
  obtain ⟨rfl, -⟩ := TopRet_det hr h2
  intro g hg b aid hl
  rw [e3] at hl
  obtain ⟨hpos, hle⟩ := lG g hg b aid hl
  have hlt : lowBound q < 2 ^ 62 := of_decide_eq_true hs
  unfold lowBound at hlt
  omega

/-- **The globals' address bound at one `InF6` program** from its `GlobInitPtr6`:
`globalsLow_of_small6` at `globalsSmall_of_F6`, vacuous without globals. -/
theorem globalsLow6At {p : Equiv.Fragment.Prog} (hp : InF6 p) (hgi : GlobInitPtr6 (lower p)) :
    ∀ s0 : FusedS, VPre (lower p) s0 → GlobalsLow (lower p) s0.2.2 := by
  intro s0 hV
  by_cases hne : (lower p).m_globals = []
  · intro g hg; rw [hne] at hg; cases hg
  · exact globalsLow_of_small6 (Equiv.Whole.EntryF6.nodup_of_F6 hp)
      (Equiv.Whole.EntryF6PtrLeaves.alias_of_F6 hp)
      (fun g hg => Equiv.Whole.EntryF6PtrA.dtyp_eqb_void_of_memTyD6 (globalOkD6 p hp g hg).2)
      hgi (Equiv.Whole.BaFX.mcfg_ba_F6 p hp) hV (globalsSmall_of_F6 hp hne)

/-- **`GlobalsLow6Stmt`** from `GlobInitPtr6` at every `InF6` program (`globalsLow6At`).
Superseded by the per-program `EntryF6PtrInit.globalsLow6_F6 hp hc`: the `CorrP`-free premise
`∀ p, InF6 p → GlobInitPtr6 (lower p)` is unsatisfiable, since `@g = global i32 %x` is `InF6` with no
`GInit6` (`EntryF6PtrInitExamples.not_globInitPtr6_PL`). Kept for its statement shape. -/
theorem globalsLow6 (hgi : ∀ p, InF6 p → GlobInitPtr6 (lower p)) :
    Equiv.Whole.EntryF6PtrLeaves.GlobalsLow6Stmt :=
  fun p hp => globalsLow6At hp (hgi p hp)

/-- **`InitLeaves6Stmt` from `GlobInitPtr6` alone** (`initLeaves6_of` at `globalOkD6` and
`globalsLow6`). Superseded by the per-program `EntryF6PtrInit.initLeaves6_F6 hp hc : InitLeaves6At p`:
the `CorrP`-free premise `hgi` is unsatisfiable, since `@g = global i32 %x` is `InF6` with no `GInit6`
(`EntryF6PtrInitExamples.not_globInitPtr6_PL`). Kept for its statement shape. -/
theorem initLeaves6_of_gi (hgi : ∀ p, InF6 p → GlobInitPtr6 (lower p)) :
    Equiv.Whole.EntryF6Ptr.InitLeaves6Stmt :=
  Equiv.Whole.EntryF6PtrLeaves.initLeaves6_of globalOkD6 hgi (globalsLow6 hgi)

/-- **(a) at one `InF6` program** from its `GlobInitPtr6` (`initLeaves6At_of` at `globalOkD6` and
`globalsLow6At`). -/
theorem initLeaves6At_of_gi {p : Equiv.Fragment.Prog} (hp : InF6 p) (hgi : GlobInitPtr6 (lower p)) :
    Equiv.Whole.EntryF6PtrLeaves.InitLeaves6At p :=
  Equiv.Whole.EntryF6PtrLeaves.initLeaves6At_of hp (globalOkD6 p hp) hgi (globalsLow6At hp hgi)

end Low

end Equiv.Whole.EntryF6PtrLow
