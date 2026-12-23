import Equiv.Sim.InstrF3

/-!
# The bridge between `RelF3.LiveF3` and `InstrF3.LocalsLive`

The code step (`InstrF3.CodeSim3`, `prefix_sim3`) needs `InstrF3.LocalsLive μ mem ex l ρ`, read
over the Vellvm locals `l` and LLVM2Lean's memory. Its ok alternative returns it, together with
`AllocaNew`, after the prefix. `R_F3` carries `RelF3.LiveF3 μ ex x ρ mem`, read over the run
position `x` and its alloca log. The glue goes from one to the other in two places:

* at block entry, or after a call returns, `instrLive_of_relLive` gives `InstrF3.LocalsLive` from
  `LiveF3`;
* after a code prefix `pre`, `relLive_of_prefix` gives `LiveF3` at the new position `x'`. Its
  premises are `InstrF3.LocalsLive` and `AllocaNew` at `(μ', mem', locals x'.st)` (from
  `CodeSim3`), and the alloca log `x'.log`, which grows by `RunHypF3.logAfter` for each `alloca`
  of `pre`.

`padG_iff` is the identity between `RelF3.PadG` and `InstrF3.MemF3.padG`.
-/

namespace Equiv.Whole.LiveBridgeF3

open Vellvm.Syntax.LLVMAst Vellvm.Syntax.DynamicTypes Vellvm.Semantics.DynamicValues
open Vellvm.Semantics.Implementations.ParamsV Vellvm.Semantics.Implementations.IPtrInfinite
open Equiv.Sim.VInstr
open Equiv.Bridge (MemMap)
open Equiv.Whole.RelF3 (LiveF3 PadG dvPtrs dvAids GlobalAid)
open Equiv.Whole.RunHypF3 (VPos LogE declAlign)
open Equiv.Sim.InstrF3 (PtrIn LiveStackPtr AllocaNew)
open LLVM2Lean.IR (Env Mem)
attribute [local instance] IPZ IPZTheory Vellvm.Semantics.Implementations.Memory.MemoryModelPrimitivesV

/-! ## The links between `PtrIn` and `dvPtrs`/`dvAids` -/

mutual
/-- A pointer leaf (`PtrIn`) is in `dvPtrs`. -/
theorem mem_dvPtrs_of_ptrIn {p : Equiv.Bridge.VPtr} : ∀ {v : dvalue}, PtrIn p v → p ∈ dvPtrs v
  | _, .base => by simp [dvPtrs]
  | _, .struct (fs := fs) hm h => by
      simp only [dvPtrs]; exact mem_dvPtrsL_of_ptrIn hm (mem_dvPtrs_of_ptrIn h)
  | _, .array (es := es) hm h => by
      simp only [dvPtrs]; exact mem_dvPtrsL_of_ptrIn hm (mem_dvPtrs_of_ptrIn h)

theorem mem_dvPtrsL_of_ptrIn {p : Equiv.Bridge.VPtr} : ∀ {vs : List dvalue} {v : dvalue},
    v ∈ vs → p ∈ dvPtrs v → p ∈ dvPtrs.dvPtrsL vs
  | [], _, hm, _ => absurd hm List.not_mem_nil
  | w :: ws, v, hm, hp => by
      simp only [dvPtrs.dvPtrsL, List.mem_append]
      rcases List.mem_cons.1 hm with rfl | hm
      · exact Or.inl hp
      · exact Or.inr (mem_dvPtrsL_of_ptrIn hm hp)
end

mutual
/-- The allocation of a single-allocation pointer leaf is in `dvAids`. -/
theorem mem_dvAids_of_mem_dvPtrs {p : Equiv.Bridge.VPtr} {aid : N} (ha : p.2 = some [aid]) :
    ∀ {v : dvalue}, p ∈ dvPtrs v → aid ∈ dvAids v
  | DVALUE_Base (DVALUE_Pointer a), h => by
      simp [dvPtrs] at h; subst h
      obtain ⟨a1, a2⟩ := p; simp at ha; subst ha
      simp [dvAids, Equiv.Bridge.VPtr.aid?]
  | DVALUE_Base (DVALUE_I _ _), h | DVALUE_Base (DVALUE_Iptr _), h
  | DVALUE_Base (DVALUE_Double _), h | DVALUE_Base (DVALUE_Float _), h
  | DVALUE_Base DVALUE_Poison, h | DVALUE_Base DVALUE_None, h
  | DVALUE_Base (DVALUE_B _ _), h => by simp [dvPtrs] at h
  | DVALUE_Struct _ fs, h => by
      simp only [dvPtrs] at h; simp only [dvAids]; exact mem_dvAidsL_of_mem_dvPtrsL ha h
  | DVALUE_Array _ es, h => by
      simp only [dvPtrs] at h; simp only [dvAids]; exact mem_dvAidsL_of_mem_dvPtrsL ha h

theorem mem_dvAidsL_of_mem_dvPtrsL {p : Equiv.Bridge.VPtr} {aid : N} (ha : p.2 = some [aid]) :
    ∀ {vs : List dvalue}, p ∈ dvPtrs.dvPtrsL vs → aid ∈ dvAids.dvAidsL vs
  | [], h => by simp [dvPtrs.dvPtrsL] at h
  | w :: ws, h => by
      simp only [dvPtrs.dvPtrsL, List.mem_append] at h
      simp only [dvAids.dvAidsL, List.mem_append]
      rcases h with h | h
      · exact Or.inl (mem_dvAids_of_mem_dvPtrs ha h)
      · exact Or.inr (mem_dvAidsL_of_mem_dvPtrsL ha h)
end

mutual
/-- A pointer of `dvPtrs` is a pointer leaf (`PtrIn`). -/
theorem ptrIn_of_mem_dvPtrs {p : Equiv.Bridge.VPtr} : ∀ {v : dvalue}, p ∈ dvPtrs v → PtrIn p v
  | DVALUE_Base (DVALUE_Pointer a), h => by simp [dvPtrs] at h; subst h; exact .base
  | DVALUE_Base (DVALUE_I _ _), h | DVALUE_Base (DVALUE_Iptr _), h
  | DVALUE_Base (DVALUE_Double _), h | DVALUE_Base (DVALUE_Float _), h
  | DVALUE_Base DVALUE_Poison, h | DVALUE_Base DVALUE_None, h
  | DVALUE_Base (DVALUE_B _ _), h => by simp [dvPtrs] at h
  | DVALUE_Struct _ fs, h => by
      simp only [dvPtrs] at h
      obtain ⟨v, hv, hp⟩ := ptrIn_of_mem_dvPtrsL h
      exact .struct hv hp
  | DVALUE_Array _ es, h => by
      simp only [dvPtrs] at h
      obtain ⟨v, hv, hp⟩ := ptrIn_of_mem_dvPtrsL h
      exact .array hv hp

theorem ptrIn_of_mem_dvPtrsL {p : Equiv.Bridge.VPtr} :
    ∀ {vs : List dvalue}, p ∈ dvPtrs.dvPtrsL vs → ∃ v ∈ vs, PtrIn p v
  | [], h => by simp [dvPtrs.dvPtrsL] at h
  | w :: ws, h => by
      simp only [dvPtrs.dvPtrsL, List.mem_append] at h
      rcases h with h | h
      · exact ⟨w, List.mem_cons_self .., ptrIn_of_mem_dvPtrs h⟩
      · obtain ⟨v, hv, hp⟩ := ptrIn_of_mem_dvPtrsL h
        exact ⟨v, List.mem_cons_of_mem _ hv, hp⟩
end

mutual
/-- An allocation of `dvAids` is that of a single-allocation pointer of `dvPtrs`. -/
theorem mem_dvPtrs_of_mem_dvAids {aid : N} :
    ∀ {v : dvalue}, aid ∈ dvAids v → ∃ p ∈ dvPtrs v, p.2 = some [aid]
  | DVALUE_Base (DVALUE_Pointer a), h => by
      obtain ⟨a1, a2⟩ := a
      simp only [dvAids] at h
      refine ⟨(a1, a2), by simp [dvPtrs], ?_⟩
      unfold Equiv.Bridge.VPtr.aid? at h
      split at h <;> simp_all
  | DVALUE_Base (DVALUE_I _ _), h | DVALUE_Base (DVALUE_Iptr _), h
  | DVALUE_Base (DVALUE_Double _), h | DVALUE_Base (DVALUE_Float _), h
  | DVALUE_Base DVALUE_Poison, h | DVALUE_Base DVALUE_None, h
  | DVALUE_Base (DVALUE_B _ _), h => by simp [dvAids] at h
  | DVALUE_Struct _ fs, h => by
      simp only [dvAids] at h; simp only [dvPtrs]; exact mem_dvPtrsL_of_mem_dvAidsL h
  | DVALUE_Array _ es, h => by
      simp only [dvAids] at h; simp only [dvPtrs]; exact mem_dvPtrsL_of_mem_dvAidsL h

theorem mem_dvPtrsL_of_mem_dvAidsL {aid : N} :
    ∀ {vs : List dvalue}, aid ∈ dvAids.dvAidsL vs → ∃ p ∈ dvPtrs.dvPtrsL vs, p.2 = some [aid]
  | [], h => by simp [dvAids.dvAidsL] at h
  | w :: ws, h => by
      simp only [dvAids.dvAidsL, List.mem_append] at h
      simp only [dvPtrs.dvPtrsL, List.mem_append]
      rcases h with h | h
      · obtain ⟨p, hp, ha⟩ := mem_dvPtrs_of_mem_dvAids h; exact ⟨p, Or.inl hp, ha⟩
      · obtain ⟨p, hp, ha⟩ := mem_dvPtrsL_of_mem_dvAidsL h; exact ⟨p, Or.inr hp, ha⟩
end

/-- An allocation of a non-excepted local is a `LiveStackPtr`'s (`InstrF3.LocalsLive`). -/
theorem live_of_aid {μ : MemMap} {m : Mem} {ex : Option local_id} {l : Vellvm.Semantics.Handlers.Local.local_env} {ρ : Env}
    (h : Equiv.Sim.InstrF3.LocalsLive μ m ex l ρ) {i : local_id} {v : dvalue}
    (hv : Maps.lookup i l = some v) (hex : ex ≠ some i) {aid : N} (ha : aid ∈ dvAids v) :
    ∃ b base k, μ.ι.blockOf aid = some (b, base) ∧ m.meta? b = some k ∧ k.kind = .stack ∧
      k.live = .alive ∧ k.hidden = false ∧ (∃ fr ∈ m.frames, b ∈ fr.blks) ∧
      ∀ o, μ.pad b o = false := by
  obtain ⟨p, hp, hpa⟩ := mem_dvPtrs_of_mem_dvAids ha
  rcases h.1 i v hv hex p (ptrIn_of_mem_dvPtrs hp) with
    ⟨addr, aid', b, base, k, rfl, hb, hk, hs, hl, hh, hfr, hpad⟩ | h0
  · simp at hpa; subst hpa; exact ⟨b, base, k, hb, hk, hs, hl, hh, hfr, hpad⟩
  · rw [hpa] at h0; cases h0

/-- `RelF3.PadG` is `InstrF3.MemF3.padG`'s statement. -/
theorem padG_iff (μ : MemMap) (m : Mem) :
    PadG μ m ↔ ∀ b o, μ.pad b o = true → ∃ k, m.meta? b = some k ∧ k.kind ≠ .stack := Iff.rfl

/-! ## At block entry: `LiveF3` gives `InstrF3.LocalsLive` -/

/-- **From `R_F3`'s invariant to the code step's** (block entry, and the caller's block after a
return). Outside `ex`, a local's pointer leaf is `(a, some [aid])` or `(a, some [])` (L0). For
`some [aid]`, (L1)'s `GlobalAid` arm is excluded by `ArgvOnly`, and the logged arm (L1/L3) is a
`LiveStackPtr`. (L4) is `NoNoprov`. -/
theorem instrLive_of_relLive {μ : MemMap} {ex : Option local_id} {x : VPos} {ρ : Env} {mem : Mem}
    (h : LiveF3 μ ex x ρ mem) : Equiv.Sim.InstrF3.LocalsLive μ mem ex (locals x.st) ρ := by
  obtain ⟨⟨h0, h4, h1, -⟩, -, hAO, -⟩ := h
  refine ⟨fun i v hv hex p hp => ?_, h4⟩
  have hpm := mem_dvPtrs_of_ptrIn hp
  rcases h0 i v hv p hpm with ⟨aid, ha⟩ | ha
  · left
    have haid := mem_dvAids_of_mem_dvPtrs ha hpm
    rcases h1 i v hv aid haid with hG | ⟨le, b, k, -, hb, hk, hl, hh, -, hs, hfr, hpad⟩
    · exact (hAO i v hv hex aid haid hG).elim
    · exact ⟨p.1, aid, b, le.base, k, by obtain ⟨_, _⟩ := p; simp at ha; simp [ha], hb, hk, hs, hl,
        hh, hfr, hpad⟩
  · exact Or.inr ha

/-! ## After a code prefix: back to `LiveF3` -/

/-- **From the code step's invariant back to `R_F3`'s** (after a call-free prefix `pre` from
position `x` to `x'`). The code step (`CodeSim3`'s ok alternative) gives `hL'` (`InstrF3.LocalsLive`
at `μ'`, `mem'` and the new locals) and `hN` (`AllocaNew`). `MemF3.padG` at `mem'` gives `hpad`.
The remaining premises are facts of the run and of the memory step:
* `hmeta`/`hfr`: block records and frame membership are kept (F3's `alloca`, `load`, `store` and
  `getelementptr` change no existing record; `LocalsLive.mono`'s premises);
* `hdom`: every block mapped by `μ` exists (`MemInv`);
* `hex`: the excepted local `ex` (`argv`) is unchanged (it is a parameter, so no instruction of
  `pre` defines it: SSA);
* `hkeep`/`hlog`/`hnew`: the log after `pre` (`RunHypF3.logAfter`, one entry per `alloca`; F3's
  `alloca` has no element count, `allocaAnnD`). It keeps the old entries (Vellvm's allocation ids
  are fresh). A new entry is an unmapped allocation held by the local of an `alloca` of `pre`, at
  that `alloca`'s base, store size and declared alignment. Every such local is logged;
* `hAI`: `AlignInv` after `pre`. The caller gets it from `AllocaNew`'s
  `0 < k.align`, `RunHypF3Align.logAfter_aligned` and `Corr.alignOk_pos`. -/
theorem relLive_of_prefix {μ μ' : MemMap} {ex : Option local_id} {x x' : VPos} {ρ ρ' : Env}
    {mem mem' : Mem} {pre : code dtyp}
    (hold : LiveF3 μ ex x ρ mem) (hle : μ.Le μ')
    (hL' : Equiv.Sim.InstrF3.LocalsLive μ' mem' ex (locals x'.st) ρ')
    (hN : AllocaNew μ μ' mem' pre (locals x'.st))
    (hpad : ∀ b o, μ'.pad b o = true → ∃ k, mem'.meta? b = some k ∧ k.kind ≠ .stack)
    (hmeta : ∀ b k, mem.meta? b = some k → mem'.meta? b = some k)
    (hfr : ∀ fr ∈ mem.frames, ∀ b ∈ fr.blks, ∃ fr' ∈ mem'.frames, b ∈ fr'.blks)
    (hdom : ∀ aid b base, μ.ι.blockOf aid = some (b, base) → ∃ k, mem.meta? b = some k)
    (hex : ∀ y, ex = some y → Maps.lookup y (locals x'.st) = Maps.lookup y (locals x.st))
    (hkeep : ∀ aid le, x.log aid = some le → x'.log aid = some le)
    (hlog : ∀ aid le, x'.log aid = some le → x.log aid = none →
      μ.ι.blockOf aid = none ∧
      (∃ y t anns md, ((IId y, INSTR_Alloca t anns), md) ∈ pre ∧ ex ≠ some y ∧
        Maps.lookup y (locals x'.st) = some (DVALUE_Base (DVALUE_Pointer (le.base, some [aid])))) ∧
      ∀ y t anns md a, ((IId y, INSTR_Alloca t anns), md) ∈ pre →
        Maps.lookup y (locals x'.st) = some (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) →
        a = le.base ∧ le.size = Vellvm.Semantics.Implementations.Sizeof.Store_size_dtyp t ∧
          le.align = declAlign t anns)
    (hnew : ∀ aid, μ.ι.blockOf aid = none → ∀ y t anns md a,
      ((IId y, INSTR_Alloca t anns), md) ∈ pre →
      Maps.lookup y (locals x'.st) = some (DVALUE_Base (DVALUE_Pointer (a, some [aid]))) →
      (x'.log aid).isSome = true)
    (hAI : Equiv.Whole.RelF3.AlignInv μ' x' mem') :
    LiveF3 μ' ex x' ρ' mem' := by
  obtain ⟨⟨h0, -, h1, hLM⟩, hSL, -, -⟩ := hold
  have hro : ∀ k : LLVM2Lean.IR.BlockMeta, k.kind = .stack → k.readOnly = false := by
    intro k hs; simp [LLVM2Lean.IR.BlockMeta.readOnly, hs]
  -- every mapped stack allocation of `μ'` is logged at `x'`
  have hSL' : Equiv.Whole.RelF3.StackLogged μ' x' mem' := by
    intro aid b base k hb hk hs
    cases hμ : μ.ι.blockOf aid with
    | some e =>
      obtain ⟨b0, base0⟩ := e
      have hb' := hle.ι aid _ hμ; rw [hb] at hb'; cases hb'
      obtain ⟨k0, hk0⟩ := hdom aid _ _ hμ
      have hk0' := hmeta _ _ hk0; rw [hk] at hk0'; cases hk0'
      obtain ⟨le, hle'⟩ := Option.isSome_iff_exists.1 (hSL aid _ _ _ hμ hk0 hs)
      simp [hkeep aid le hle']
    | none =>
      obtain ⟨y, t, anns, md, -, hy, hl, -⟩ := hN aid b base hμ hb
      exact hnew aid hμ y t anns md base hy hl
  -- the log matches `μ'` and `mem'`
  have hLM' : Equiv.Whole.RelF3.LogMatch μ' x' mem' := by
    intro aid le hl
    cases hx : x.log aid with
    | some le0 =>
      have := hkeep aid le0 hx; rw [hl] at this; cases this
      obtain ⟨b, k, hb, hk, hsz, hal⟩ := hLM aid le hx
      exact ⟨b, k, hle.ι _ _ hb, hmeta _ _ hk, by rw [hsz, hle.size _ _ hb], hal⟩
    | none =>
      obtain ⟨hμ, ⟨y, t, anns, md, hy, hey, hly⟩, hall⟩ := hlog aid le hl hx
      obtain ⟨b, base, k, hb, hk, -, -, -, -, -⟩ :=
        live_of_aid hL' hly hey (aid := aid) (by simp [dvAids, Equiv.Bridge.VPtr.aid?])
      obtain ⟨y0, t0, anns0, md0, k0, hy0, hl0, hk0, -, -, -, -, -, hsz, hdvd, -⟩ := hN aid b base hμ hb
      obtain ⟨rfl, hsz', hal'⟩ := hall y0 t0 anns0 md0 base hy0 hl0
      rw [hk] at hk0; cases hk0
      refine ⟨b, k, hb, hk, by rw [hsz, hsz'], fun al _ hal => ?_⟩
      rw [hal'] at hal; exact Nat.dvd_trans hal hdvd
  refine ⟨⟨fun i v hv p hp => ?_, hL'.2, fun i v hv aid ha => ?_, hLM'⟩, hSL', ?_, hpad, hAI⟩
  · -- (L0)
    by_cases hei : ex = some i
    · subst hei; rw [hex i rfl] at hv; exact h0 i v hv p hp
    · rcases hL'.1 i v hv hei p (ptrIn_of_mem_dvPtrs hp) with
        ⟨addr, aid, -, -, -, rfl, -⟩ | h
      · exact Or.inl ⟨aid, rfl⟩
      · exact Or.inr h
  · -- (L1)/(L3)
    by_cases hei : ex = some i
    · subst hei; rw [hex i rfl] at hv
      rcases h1 i v hv aid ha with ⟨b, r, k, hb, hk, hg⟩ | ⟨le, b, k, hl, hb, hk, h2, h3, h4, h5, ⟨fr, hfr', hbf⟩, h6⟩
      · exact Or.inl ⟨b, r, k, hle.ι _ _ hb, hmeta _ _ hk, hg⟩
      · obtain ⟨fr', hfr'', hb'⟩ := hfr fr hfr' b hbf
        exact Or.inr ⟨le, b, k, hkeep _ _ hl, hle.ι _ _ hb, hmeta _ _ hk, h2, h3, h4, h5,
          ⟨fr', hfr'', hb'⟩, by rw [hle.pad]; exact h6⟩
    · obtain ⟨b, base, k, hb, hk, hs, hl, hh, hfr', hpad'⟩ := live_of_aid hL' hv hei ha
      obtain ⟨le, hle'⟩ := Option.isSome_iff_exists.1 (hSL' aid b base k hb hk hs)
      obtain ⟨b', k', hb', hk', -⟩ := hLM' aid le hle'
      rw [hb] at hb'; cases hb'
      exact Or.inr ⟨le, b, k, hle', hb, hk, hl, hh, hro k hs, hs, hfr', hpad'⟩
  · -- `ArgvOnly`
    intro i v hv hei aid ha ⟨b', r, k', hb', hk', hg⟩
    obtain ⟨b, base, k, hb, hk, hs, -⟩ := live_of_aid hL' hv hei ha
    rw [hb] at hb'; cases hb'; rw [hk] at hk'; cases hk'; rw [hs] at hg; cases hg

end Equiv.Whole.LiveBridgeF3
