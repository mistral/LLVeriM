import LLVM2Lean.IR.Memory.Model.Effects

/-!
# Module initialisation in the generic view: `alloc` with flags, `initGlobal`

Module initialisation (`initModule`, `IR/Sem/Run.lean`; docs: modules and global values, "Globals,
functions and labels as blocks"; calls, "Function pointers and code blocks") allocates every global
and code block with its `unnamed`/`label` flags given at allocation (`Mem.allocGlobal`,
`Mem.allocFunc`, both `Mem.alloc` at a kind: `allocGlobal_eq_run`, `allocFunc_eq_run`), then writes
the initialisers (`Mem.initGlobal`). The step facts and per-law lemmas of `Model.Laws` for them:

* `alloc` with flags: the flags are static fields, fixed by the arguments, so two runs from equal
  `glob` append the same record (`alloc_congr`, `alloc_readDet`);
* `initGlobal b t v` writes `encodeInit t v size` over the whole block `b` (read-only blocks
  included): its checks (`storable`, `admits`, the size) read the static size only, so it reads
  no record and no cell (`initGlobal_congr`, `effect_write`).
-/

namespace LLVM2Lean.IR.MemInst
open FVM

open LLVM2Lean.IR Std FVM.Memory MemModel

/-! ## `allocGlobal`, `allocFunc` are `alloc` -/

theorem allocGlobal_eq_run (m : Mem) (size align : Nat) (ro : Bool) (c : Nat) (u : Bool)
    (s : AddrSpace) (r : Region) : m.allocGlobal size align ro c u s r =
      MemInst.run (Op.alloc size align (if ro then .const else .global) .alive c u false s r) m :=
  rfl

theorem allocFunc_eq_run (m : Mem) (c : Nat) (u l : Bool) :
    m.allocFunc c u l = MemInst.run (Op.alloc 0 1 .func .alive c u l) m := rfl

/-- **(7) for `alloc`** (with its flags): `alloc_congr`, `effect_push`. -/
theorem alloc_readDet {size align c : Nat} {kind : Kind} {live : Live} {u l : Bool}
    {s : AddrSpace} {r : Region} {m₁ m₂ : Mem} (hw₁ : m₁.HWf) (hw₂ : m₂.HWf)
    (hg : globOf m₁ = globOf m₂) :
    OutcomeAgree (μ := Mem) (MemInst.fp (Op.alloc size align kind live c u l s r) m₁) m₁ m₂
      (MemInst.run (Op.alloc size align kind live c u l s r) m₁)
      (MemInst.run (Op.alloc size align kind live c u l s r) m₂) := by
  show OutcomeAgree _ m₁ m₂ (m₁.alloc size align kind live c u l s r)
    (m₂.alloc size align kind live c u l s r)
  rcases alloc_congr (place_eq_of_glob hg hw₁.placed.marked hw₂.placed.marked) (size := size)
    (align := align) (c := c) (kind := kind) (live := live) u l s r
    with ⟨h₁, h₂⟩ | ⟨x, h₁, h₂⟩
  · rw [h₁, h₂]; exact rfl
  · rw [h₁, h₂, ← size_eq_of_glob hg]
    exact ⟨rfl, effect_push hw₁ hw₂ hg rfl rfl rfl rfl
      ⟨congrArg Glob.frames hg, congrArg Glob.used hg, congrArg Glob.peak hg,
          congrArg Glob.copies hg⟩
      (fun _ h => h) (fun _ h => h)⟩

/-! ## `initGlobal` -/

/-- What a successful `initGlobal` did: write the initialiser over the whole block. -/
theorem initGlobal_ok {m m' : Mem} {b : BlockId} {t : Ty} {v : Val}
    (h : m.initGlobal b t v = .ok m') :
    ∃ k, m.meta? b = some k ∧ t.storeSize ≤ k.size ∧
      m' = m.writeBytes b 0 (encodeInit t v k.size) := by
  unfold Mem.initGlobal at h
  split at h
  · cases h
  split at h
  · rename_i k hk
    split at h
    · rename_i hc
      cases h
      exact ⟨k, hk, hc.2, rfl⟩
    · cases h
  · cases h

/-- **`initGlobal` agreement**: its checks read the static size only (global), so both runs fail
alike or write the same bytes over the same block. -/
theorem initGlobal_congr {m₁ m₂ : Mem} (hg : globOf m₁ = globOf m₂) (b : BlockId) (t : Ty)
    (v : Val) :
    (∃ e, m₁.initGlobal b t v = .error e ∧ m₂.initGlobal b t v = .error e) ∨
    ∃ n, t.storeSize ≤ n ∧ (m₁.meta? b).map (·.size) = some n ∧
      m₁.initGlobal b t v = .ok (m₁.writeBytes b 0 (encodeInit t v n)) ∧
      m₂.initGlobal b t v = .ok (m₂.writeBytes b 0 (encodeInit t v n)) := by
  have hs : (m₁.meta? b).map (·.size) = (m₂.meta? b).map (·.size) := by
    rw [map_meta?_glob m₁ b _ (fun _ => rfl), map_meta?_glob m₂ b _ (fun _ => rfl), hg]
  unfold Mem.initGlobal
  by_cases ht : ¬ t.storable = true
  · rw [ite_eq_left ht, ite_eq_left ht]; exact Or.inl ⟨_, rfl, rfl⟩
  · rw [ite_eq_right ht, ite_eq_right ht]
    cases h₁ : m₁.meta? b with
    | none =>
      cases h₂ : m₂.meta? b with
      | none => exact Or.inl ⟨_, rfl, rfl⟩
      | some k => rw [h₁, h₂] at hs; cases hs
    | some k₁ =>
      cases h₂ : m₂.meta? b with
      | none => rw [h₁, h₂] at hs; cases hs
      | some k₂ =>
        rw [h₁, h₂] at hs
        have hk : k₂.size = k₁.size := (Option.some.inj hs).symm
        dsimp only
        rw [hk]
        by_cases hc : t.admits v = true ∧ t.storeSize ≤ k₁.size
        · rw [ite_eq_left hc, ite_eq_left hc]
          exact Or.inr ⟨k₁.size, hc.2, rfl, rfl, rfl⟩
        · rw [ite_eq_right hc, ite_eq_right hc]
          exact Or.inl ⟨_, rfl, rfl⟩

section initGlobal
variable {b : BlockId} {t : Ty} {v : Val} {m m' : Mem} {u : Unit}

theorem initGlobal_unchanged (h : MemInst.run (Op.initGlobal b t v) m = .ok (u, m')) {l : BlockId × Nat}
    (hl : ¬ (MemInst.fp (Op.initGlobal b t v) m).wcells l) (hs : (cellOf m l).isSome) :
    cellOf m' l = cellOf m l := by
  obtain ⟨k, hk, hle, rfl⟩ := initGlobal_ok (unitAns_eq_ok h)
  apply cellOf_writeBytes_of_not
  rintro ⟨hb, -, -⟩
  exact hl ⟨hb, (inBlock_glob m l).mpr hs⟩

theorem initGlobal_view (h : MemInst.run (Op.initGlobal b t v) m = .ok (u, m')) :
    infoOf m' = infoOf m ∧ globOf m' = globOf m ∧
      ∀ l, (cellOf m' l).isSome = (cellOf m l).isSome := by
  obtain ⟨k, -, -, rfl⟩ := initGlobal_ok (unitAns_eq_ok h)
  exact ⟨rfl, rfl, fun l => cellOf_writeBytes_isSome _ _ _ _ l⟩

end initGlobal

/-- **(7) for `initGlobal`**: `initGlobal_congr`, `effect_write`. -/
theorem initGlobal_readDet {b : BlockId} {t : Ty} {v : Val} {m₁ m₂ : Mem}
    (hg : globOf m₁ = globOf m₂) :
    OutcomeAgree (μ := Mem) (MemInst.fp (Op.initGlobal b t v) m₁) m₁ m₂
      (MemInst.run (Op.initGlobal b t v) m₁) (MemInst.run (Op.initGlobal b t v) m₂) := by
  show OutcomeAgree _ m₁ m₂ (unitAns (m₁.initGlobal b t v)) (unitAns (m₂.initGlobal b t v))
  rcases initGlobal_congr hg b t v with ⟨e, h₁, h₂⟩ | ⟨n, hle, hn, h₁, h₂⟩
  · rw [h₁, h₂]; exact rfl
  · rw [h₁, h₂]
    refine ⟨rfl, effect_write hg b 0 _ (fun l hl => ?_) (fun _ h => h)⟩
    obtain ⟨hb, kg, hkg, hlt⟩ := hl
    refine ⟨hb, Nat.zero_le _, ?_⟩
    rw [length_encodeInit v hle, Nat.zero_add]
    simp only [globOf, Array.getElem?_map] at hkg
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hkg
    have hk' : m₁.meta? b = some k := by rw [← hb]; exact hk
    rw [hk'] at hn
    cases hn
    exact hlt

end LLVM2Lean.IR.MemInst
