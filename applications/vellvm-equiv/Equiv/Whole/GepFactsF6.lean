import Equiv.Sim.GepF6
import Equiv.Corr.FactsF6
import Equiv.Whole.LiveBridgeF3

/-!
# The facts of an F6 `getelementptr`

`gep_facts6`: a `getelementptr` instruction in a block of `lower p` (`InF6 p`) has an F6 memory
source type (`GepF6.memTyD6`), an F5 atom base, a non-empty list of integer indices, and a source
type of store size below `2^63` (`gepSizeD`). These are the `GepF6.gep_sim6A` premises read from the
fragment, as `FragmentF5.opF3_5_ft` does at F5.

`instrX6_of_mem'` is a local copy of `FactsF6Heads.instrX6_of_mem`. `memTyD6_ft`/`memDt6_eq` are
`FragmentF5.memTyD5_ft`/`memDt5_eq` at F6 (with `ptr`). `localsLive6_of_liveF6` reads
`WalkOkF6.LocalsLive6` off `RelF6.LiveF6`, and `localsLive6_of_liveF6W` at any `wild`; these are the only
proofs of the two facts, which other modules restate as one-term instances.
-/

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Syntax.TypToDtyp Vellvm.Syntax.CFG
open Vellvm.Syntax.Traversal Vellvm.Syntax.ModuleRefs
open Equiv.Fragment Equiv.FragX Equiv.Corr Equiv.Corr.FactsF6

namespace Equiv.Whole.GepFactsF6

/-- Local copy of `FactsF6Heads.instrX6_of_mem` (module docstring). -/
theorem instrX6_of_mem' {p : Prog} (hp : InF6 p) {d : VDef} (hd : d ∈ (lower p).m_definitions)
    {b : block dtyp} (hb : b ∈ d.df_instrs.blks) {id : instr_id} {i : instr dtyp} {md}
    (hi : ((id, i), md) ∈ b.blk_code) :
    ∃ ha id0 i0, instrX 6 false (envOf p) ha (id0, i0) = true ∧
      i = tfmap (T := instr) (typ_to_dtyp ((resolve_module_refs p).flatMap type_defs_of))
        (resolve_instr (attribute_groups p) (callee_attrs p) i0) := by
  obtain ⟨d0, hd0, rfl⟩ := lower_def_mem hd
  obtain ⟨rt, -, hbs, -⟩ := defX6_parts (defX6_of_inF6 hp hd0)
  rw [LowerF4.lowerDef_blks, List.mem_map] at hb
  obtain ⟨b0, hb0, rfl⟩ := hb
  rw [LowerF4.lowB_code, List.mem_map] at hi
  obtain ⟨⟨⟨id0, i0⟩, md0⟩, hm, he⟩ := hi
  have h := hbs b0 hb0
  simp only [blockX, Bool.and_eq_true, List.all_eq_true] at h
  have hx := (h.1.2 _ hm).1
  simp only [Prod.mk.injEq] at he
  exact ⟨_, id0, i0, hx, he.1.2.symm⟩

section Env
variable (env : List (ident × typ))
local notation "τ" => typ_to_dtyp env
mutual
/-- `memDt` is `typ_to_dtyp` on F6's memory types (`FragmentF5.memDt5_eq` with `ptr`). -/
theorem memDt6_eq : (t : typ) → memTyOk 6 t = true → τ t = memDt t
  | t, h => by
    rcases memTyOk6_cases h with ⟨sz, rfl, -⟩ | ⟨n, sz, rfl, -, -⟩ | ⟨n, u, he, -, hu⟩ |
      ⟨ts, he, -, hts⟩ | ⟨u, rfl⟩ | rfl | rfl
    · rw [typ_to_dtyp_I]; rfl
    · rw [typ_to_dtyp_VecI]; rfl
    · subst he; rw [typ_to_dtyp_Array, memDt6_eq u hu]; rfl
    · subst he; rw [typ_to_dtyp_Struct, memDtL6_eq ts hts]; rfl
    · rw [typ_to_dtyp_Pointer]; rfl
    · rw [LowerF3.typ_to_dtyp_FP]; rfl
    · rw [LowerF3.typ_to_dtyp_FP]; rfl
termination_by t => sizeOf t
decreasing_by all_goals (subst_vars; simp_wf; try omega)
theorem memDtL6_eq : (ts : List typ) → memTyOkL 6 ts = true → ts.map τ = memDtL ts
  | [], _ => rfl
  | t :: ts, h => by
    simp only [memTyOkL, Bool.and_eq_true] at h
    rw [List.map_cons, memDt6_eq t h.1, memDtL6_eq ts h.2]; rfl
termination_by ts => sizeOf ts
decreasing_by all_goals (simp_wf; omega)
end

mutual
/-- F6 memory types lower to `GepF6.memTyD6` (`FragmentF5.memTyD5_ft` with `ptr`). -/
theorem memTyD6_ft : (t : typ) → memTyOk 6 t = true → Equiv.Sim.GepF6.memTyD6 (τ t) = true
  | t, h => by
    rcases Equiv.Corr.FactsF6.memTyOk6_cases h with ⟨w, rfl, hw⟩ | ⟨n, w, rfl, hn, hw⟩ | ⟨n, u, he, hn, hu⟩ |
      ⟨ts, he, hne, hts⟩ | ⟨u, rfl⟩ | rfl | rfl
    · rw [Equiv.Corr.typ_to_dtyp_I]; exact hw
    · rw [Equiv.Corr.typ_to_dtyp_VecI]; simp [Equiv.Sim.GepF6.memTyD6, hn, hw]
    · subst he; rw [Equiv.Corr.typ_to_dtyp_Array]; simp only [Equiv.Sim.GepF6.memTyD6, Bool.and_eq_true, bne_iff_ne, ne_eq]
      exact ⟨hn, memTyD6_ft u hu⟩
    · subst he; rw [Equiv.Corr.typ_to_dtyp_Struct]
      simp only [Equiv.Sim.GepF6.memTyD6, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, ne_eq,
        List.map_eq_nil_iff]
      exact ⟨hne, memTyD6L_ft ts hts⟩
    · rw [Equiv.Corr.typ_to_dtyp_Pointer]; rfl
    · rw [Equiv.Corr.LowerF3.typ_to_dtyp_FP]; rfl
    · rw [Equiv.Corr.LowerF3.typ_to_dtyp_FP]; rfl
termination_by t => sizeOf t
decreasing_by all_goals (subst_vars; simp_wf; try omega)
theorem memTyD6L_ft : (ts : List typ) → memTyOkL 6 ts = true → Equiv.Sim.GepF6.memTyD6L (ts.map τ) = true
  | [], _ => rfl
  | t :: ts, h => by
    simp only [memTyOkL, Bool.and_eq_true] at h
    simp only [List.map_cons, Equiv.Sim.GepF6.memTyD6L, Bool.and_eq_true]
    exact ⟨memTyD6_ft t h.1, memTyD6L_ft ts h.2⟩
termination_by ts => sizeOf ts
decreasing_by all_goals (simp_wf; omega)
end

/-- `gepSizeOk` lowers to `gepSizeD` on F6 memory types. -/
theorem gepSize6_ft (t : typ) (hm : memTyOk 6 t = true) (h : gepSizeOk t = true) :
    gepSizeD (τ t) = true := by
  rw [memDt6_eq env t hm]; exact h
end Env

/-- **The facts of an F6 `getelementptr`** (module docstring). -/
theorem gep_facts6 {p : Prog} (hp : InF6 p) {d : VDef}
    (hd : d ∈ (lower p).m_definitions)
    {b : block dtyp} (hb : b ∈ d.df_instrs.blks) {x : raw_id} {fl : gep_flags} {dt pt : dtyp} {e : exp dtyp}
    {idxs : List (dtyp × exp dtyp)} {md}
    (hi : ((IId x, INSTR_Op (OP_GetElementPtr fl dt (pt, e) idxs)), md) ∈ b.blk_code) :
    Equiv.Sim.GepF6.memTyD6 dt = true ∧ atomD5 (globNamesD (lower p)) e = true ∧
      idxs.isEmpty = false ∧ idxs.all (fun (ti, _) => intTyD ti) = true ∧ gepSizeD dt = true := by
  obtain ⟨ha, id0, i0, hx, he⟩ := instrX6_of_mem' hp hd hb hi
  rw [LowerF4.globNamesD_lower]
  rcases id0 with _ | _ <;> cases i0 <;> simp [resolve_instr, tfmap] at he
  all_goals first
    | (simp [instrX, instrOk, instrF3] at hx; done)
    | skip
  rename_i op0
  simp only [instrX, Bool.or_eq_true] at hx
  rcases hx with (h | h) | h
  · cases op0 <;> (try simp [instrOk, opOk] at h) <;> rw [ft_exp] at he <;> simp [ft_exp.ftexp] at he
  rotate_left
  · simp [instrF3] at h
  cases op0 <;> rw [ft_exp] at he <;> simp [ft_exp.ftexp] at he
  rename_i t0 pp0 idxs0
  rcases pp0 with ⟨pt0, p0⟩
  obtain ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl⟩ := he
  replace h : opF3 6 (envOf p).gl (OP_GetElementPtr fl t0 (pt0, p0) idxs0) = true := by
    simpa [opX, opOk, opF2, opF5, opF6] using h
  simp only [opF3, Bool.and_eq_true, List.all_eq_true] at h
  have hgl : (envOf p).gl = List.map (fun x => x.g_ident) (globals p) := rfl
  refine ⟨memTyD6_ft _ t0 h.1.1.1.1.1, ?_, by simpa [tfmap] using h.1.1.2, ?_,
    gepSize6_ft _ t0 h.1.1.1.1.1 h.2⟩
  · rw [← hgl]; exact Equiv.Corr.LowerF5.atomD5_ft _ _ p0 (atomX_six _ _ h.1.1.1.2)
  · simp only [tfmap, List.all_eq_true, List.mem_map]
    rintro _ ⟨⟨ti, i⟩, hm, rfl⟩
    simp only [ft_exp.ftexp]; exact Lower.intTy_ft _ _ (h.1.2 _ hm).1
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite in
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

open Equiv.Whole.LiveBridgeF3 (mem_dvPtrs_of_ptrIn mem_dvAids_of_mem_dvPtrs) in
/-- **`RelF6.LiveF6` gives `WalkOkF6.LocalsLive6`** (`WalkSideF4.instrLive4_of_liveF4` at F6; the one
copy: `InstrF6Mem`'s and `MemIntrLib6`'s are its instances): (L0)
gives one allocation id or `some []`; (L1) gives a global/const block (`GlobalPtr`, by `ArgvOnly4`),
a heap block (`HeapPtr`) or a logged stack block (`StackPtr6`, no liveness); `NoNoprov` is (L4). -/
theorem localsLive6_of_liveF6 {μ : Equiv.Bridge.MemMap} {ex : Option local_id} {x : Equiv.Whole.RunHypF3.VPos}
    {ρ : LLVM2Lean.IR.Env} {mem : LLVM2Lean.IR.Mem} (h : Equiv.Whole.RelF6.LiveF6 μ ex x ρ mem) :
    Equiv.Whole.WalkOkF6.LocalsLive6 μ mem ex (Equiv.Sim.VInstr.locals x.st) ρ := by
  obtain ⟨⟨h0, h4, h1, -⟩, -, -, hAO, -⟩ := h
  refine ⟨fun i v hv hex p hp => ?_, h4⟩
  have hpm := mem_dvPtrs_of_ptrIn hp
  rcases h0 i v hv p hpm with ⟨aid, ha⟩ | ha
  · obtain ⟨addr, pr⟩ := p
    simp only at ha
    subst ha
    have haid := mem_dvAids_of_mem_dvPtrs (p := (addr, some [aid])) rfl hpm
    rcases h1 i v hv aid haid with hG | ⟨b, r, k, fam, hb, hk, hkind, hpad, -⟩ |
        ⟨le, b, k, -, hb, hk, hh, -, hs, hpad⟩
    · obtain ⟨b, r, k, hb, hk, hgc⟩ := hG
      obtain ⟨b', r', k', hb', hk', hl, hh, hpad⟩ := hAO i v hv hex aid haid ⟨b, r, k, hb, hk, hgc⟩
      rw [hb] at hb'; cases hb'; rw [hk] at hk'; cases hk'
      exact .inr (.inr (.inl ⟨addr, aid, b, r, k, rfl, hb, hk, hgc, hl, hh, hpad⟩))
    · exact .inr (.inl ⟨addr, aid, b, r, k, fam, rfl, hb, hk, hkind, hpad⟩)
    · exact .inl ⟨addr, aid, b, le.base, k, rfl, hb, hk, hs, hh, hpad⟩
  · exact .inr (.inr (.inr ha))

open Equiv.Whole.LiveBridgeF3 (mem_dvPtrs_of_ptrIn mem_dvAids_of_mem_dvPtrs) in
/-- **`RelF6.LiveF6` gives `WalkOkF6.LocalsLive6`, at any `wild`** (the one copy):
at `false` it is `localsLive6_of_liveF6`; at `true` (L0)'s `p.2 = some []` and `p.2 = none` leaves
are `NullOrWild6 true`, and `NoprovOk6 true` is `True`. `FreeSiteF6`, `LdStW6`, `StoreW6` and
`PtrOpWildF6` state their `localsLive6_of_liveF6W` as instances of this one. -/
theorem localsLive6_of_liveF6W {wild : Bool} {μ : Equiv.Bridge.MemMap} {ex : Option local_id}
    {x : Equiv.Whole.RunHypF3.VPos} {ρ : LLVM2Lean.IR.Env} {mem : LLVM2Lean.IR.Mem}
    (h : Equiv.Whole.RelF6.LiveF6 μ ex x ρ mem wild) :
    Equiv.Whole.WalkOkF6.LocalsLive6 μ mem ex (Equiv.Sim.VInstr.locals x.st) ρ wild := by
  cases wild with
  | false => exact localsLive6_of_liveF6 h
  | true =>
  obtain ⟨⟨h0, -, h1, -⟩, -, -, hAO, -⟩ := h
  refine ⟨fun i v hv hex p hp => ?_, trivial⟩
  have hpm := mem_dvPtrs_of_ptrIn hp
  rcases h0 i v hv p hpm with ⟨aid, ha⟩ | ha | ha
  · obtain ⟨addr, pr⟩ := p
    simp only at ha
    subst ha
    have haid := mem_dvAids_of_mem_dvPtrs (p := (addr, some [aid])) rfl hpm
    rcases h1 i v hv aid haid with hG | ⟨b, r, k, fam, hb, hk, hkind, hpad, -⟩ |
        ⟨le, b, k, -, hb, hk, hh, -, hs, hpad⟩
    · obtain ⟨b, r, k, hb, hk, hgc⟩ := hG
      obtain ⟨b', r', k', hb', hk', hl, hh, hpad⟩ := hAO i v hv hex aid haid ⟨b, r, k, hb, hk, hgc⟩
      rw [hb] at hb'; cases hb'; rw [hk] at hk'; cases hk'
      exact .inr (.inr (.inl ⟨addr, aid, b, r, k, rfl, hb, hk, hgc, hl, hh, hpad⟩))
    · exact .inr (.inl ⟨addr, aid, b, r, k, fam, rfl, hb, hk, hkind, hpad⟩)
    · exact .inl ⟨addr, aid, b, le.base, k, rfl, hb, hk, hs, hh, hpad⟩
  · exact .inr (.inr (.inr (.inl ha)))
  · exact .inr (.inr (.inr (.inr ha)))

end Equiv.Whole.GepFactsF6
