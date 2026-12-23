import Equiv.Ops.MemInvInitF4L
import Equiv.Ops.PlaceOk

/-!
# LLVM2Lean's set-up returns when the globals are small

`initModule` (LLVM2Lean `IR/Sem/Run.lean`) allocates one block per global
(`allocGlobal g.ty.allocSize g.blockAlign`), then zero-size code blocks (`allocFunc`), and writes the
initialisers (`initGlobal`). The only ways it can fail on a module without kernels and with plain
globals are `oom` at a global's allocation, and an initialiser that is not storable, not admitted,
or larger than its block. `PlaceOk.alloc_ne_oom` excludes `oom` while the live bytes plus the new
block stay within `PlaceOk.B = 2^22` and the alignment is at most `B`. The live bytes before the
`k`-th global are the earlier globals' `allocSize`s (code blocks have size 0), so a bound on the sum
of the globals' `allocSize`s (`gsum`) suffices.

* `initModule_QT`: under that bound (with the initial live bytes `L0`), every run of `initModule`
  returns quietly, with at most `L0 + gsum` live bytes.
* `argvSetupL_QT_live`: `argvSetupL file`'s two allocations (`len + 1` and 16 bytes, alignment 8)
  return when that many bytes are left.
* `initModule_ret`, `mainSetupL_ret`: the `.ret []` forms from `St.init` that the G1 entry lemmas
  (`GlueF4.entry_main0_F4`/`entry_main_argc_F4`) take.
-/

namespace Equiv.Ops.InitModuleNoOom

open LLVM2Lean FVM LLVM2Lean.IR Equiv.Sim.L Equiv.Ops.PlaceOk

/-- The bytes of the globals' blocks. -/
def gsum (gs : List Global) : Nat := (gs.map (·.ty.allocSize)).sum

theorem gsum_append (a b : List Global) : gsum (a ++ b) = gsum a + gsum b := by
  simp [gsum]

theorem gsum_cons (g : Global) (gs : List Global) : gsum (g :: gs) = g.ty.allocSize + gsum gs := by
  simp [gsum]

theorem total_append (a b : List Layout.Range) : total (a ++ b) = total a + total b := by
  simp [total]

/-! ## Live bytes and metadata through the set-up's memory steps -/

theorem liveBytes_alloc {m m' : Mem} {size align c : Nat} {kind : Kind} {live : Live} {u l : Bool}
    {sp : AddrSpace} {r : Region} {cp : Bool} {p : Ptr}
    (h : m.alloc size align kind live c u l sp r cp = .ok (p, m')) :
    liveBytes m' = liveBytes m + (if live = .alive then size else 0) := by
  obtain ⟨x, -, -, rfl⟩ := Mem.alloc_eq_ok h
  unfold liveBytes
  rw [Equiv.Sim.L.occupied_push]
  by_cases hl : live = .alive <;> simp [hl, total, BlockMeta.range]

theorem meta?_alloc_old {m m' : Mem} {size align c : Nat} {kind : Kind} {live : Live} {u l : Bool}
    {sp : AddrSpace} {r : Region} {cp : Bool} {p : Ptr}
    (h : m.alloc size align kind live c u l sp r cp = .ok (p, m')) {b : BlockId} {k : BlockMeta}
    (hb : m.meta? b = some k) : m'.meta? b = some k := by
  obtain ⟨x, -, -, rfl⟩ := Mem.alloc_eq_ok h
  rw [Mem.meta?_push]
  split
  · rename_i e; subst e; simp [Mem.meta?] at hb
  · exact hb

theorem liveBytes_initGlobal {m m' : Mem} {b : BlockId} {t : Ty} {v : Val}
    (h : m.initGlobal b t v = .ok m') : liveBytes m' = liveBytes m := by
  unfold liveBytes Mem.occupied
  rw [MemInvInitF4.initGlobal_blocks h]

theorem meta?_initGlobal {m m' : Mem} {b : BlockId} {t : Ty} {v : Val}
    (h : m.initGlobal b t v = .ok m') (b' : BlockId) : m'.meta? b' = m.meta? b' := by
  simp only [Mem.meta?, MemInvInitF4.initGlobal_blocks h]

/-- **A global's allocation is not `oom`** under the bound: it returns. -/
theorem allocGlobal_ok (m : Mem) {size align : Nat} (ro : Bool) (c : Nat) (u : Bool)
    (sp : AddrSpace) (r : Region) (hT : liveBytes m + size ≤ B) (hA : align ≤ B) :
    ∃ p m', m.allocGlobal size align ro c u sp r = .ok (p, m') := by
  unfold Mem.allocGlobal
  cases h : m.alloc size align (if ro then .const else .global) .alive c u false sp r with
  | ok pm => exact ⟨pm.1, pm.2, rfl⟩
  | error e =>
    obtain ⟨rfl, -⟩ := Mem.alloc_oom h
    exact absurd h (alloc_ne_oom m _ _ c u false sp r false hT hA)

/-- An initialiser that is storable, admitted, and fits its block is written. -/
theorem initGlobal_ok {m : Mem} {b : BlockId} {t : Ty} {v : Val} {k : BlockMeta}
    (hst : t.storable = true) (hk : m.meta? b = some k) (ha : t.admits v = true)
    (hs : t.storeSize ≤ k.size) :
    m.initGlobal b t v = .ok (m.writeBytes b 0 (encodeInit t v k.size)) := by
  unfold Mem.initGlobal
  simp [hst, hk, ha, hs]

/-! ## Quiet triples -/

section
variable [Who]

theorem QT.memWrite {P : St → Prop} {f : Mem → Except Outcome Mem} {Q : Unit → St → Prop}
    (h : ∀ s, P s → ∃ mm, f s.mem = .ok mm ∧ Q () (s.setMem mm)) :
    QT P (IR.memWrite f : M Unit) Q := fun o s hs => by
  obtain ⟨mm, hf, hq⟩ := h s hs
  exact ⟨(), s.setMem mm, by rw [run_memWrite, hf], hq⟩

/-- `forIn` with the remaining list known: the prefix and the step's element are a split of
`all`. -/
theorem QT.forIn_suffix {β γ : Type} {f : γ → β → M (ForInStep β)} (I : List γ → β → St → Prop)
    (all : List γ)
    (hf : ∀ pre x rest b, pre ++ x :: rest = all →
      QT (I pre b) (f x b) (fun r s => ∃ b', r = .yield b' ∧ I (pre ++ [x]) b' s)) :
    ∀ (xs pre : List γ) (b : β), pre ++ xs = all → QT (I pre b) (forIn xs b f) (I all)
  | [], pre, b, h => by
    rw [List.forIn_nil]
    rw [List.append_nil] at h
    subst h
    exact Equiv.Sim.L.QT.pure b fun _ h => h
  | x :: xs, pre, b, h => by
    rw [List.forIn_cons]
    refine (hf pre x xs b h).bind fun r => ?_
    cases r with
    | done b' => exact Equiv.Sim.L.QT.false fun _ ⟨_, h, _⟩ => by cases h
    | yield b' =>
      refine (QT.forIn_suffix I all hf xs (pre ++ [x]) b' (by simpa using h)).pre
        fun s ⟨b'', h, hs⟩ => ?_
      cases h; exact hs

/-- `n` environment answers (`chooseEnvs`, `IR/Sem/Havoc.lean:1108`) return quietly, keeping an
invariant that tick bumps keep. -/
theorem QT.chooseEnvs {P : St → Prop} (hb : ∀ s, P s → P (HasTicks.bump s .env)) :
    ∀ n, QT P (chooseEnvs n : M (List Nat)) (fun _ => P)
  | 0 => by unfold IR.chooseEnvs; exact Equiv.Sim.L.QT.pure _ fun _ h => h
  | n + 1 => by
    unfold IR.chooseEnvs
    refine Equiv.Sim.L.QT.bind (R := fun _ => P) (fun _ s hs => ⟨_, _, rfl, hb s hs⟩) fun _ => ?_
    exact (QT.chooseEnvs hb n).bind fun _ => Equiv.Sim.L.QT.pure _ fun _ h => h

/-- The globals' blocks carry their sizes. -/
def SizesOk (gps : List (Global × Ptr)) (mm : Mem) : Prop :=
  ∀ x ∈ gps, ∃ k, mm.meta? x.2.blk = some k ∧ k.size = x.1.ty.allocSize

theorem SizesOk.alloc {gps : List (Global × Ptr)} {m m' : Mem} (h : SizesOk gps m)
    {size align c : Nat} {kind : Kind} {live : Live} {u l : Bool}
    {sp : AddrSpace} {r : Region} {cp : Bool} {p : Ptr}
    (e : m.alloc size align kind live c u l sp r cp = .ok (p, m')) : SizesOk gps m' := by
  intro x hx
  obtain ⟨k, hk, hs⟩ := h x hx
  exact ⟨k, meta?_alloc_old e hk, hs⟩

/-- **`initModule` returns quietly** on a module without kernels and with plain globals whose
initialisers evaluate purely to storable, admitted values, when the live bytes `L0` before it plus
the globals' sizes are within `B` and every global's alignment is at most `B`. -/
theorem initModule_QT {m : Module} (hk : m.kernels = [])
    (hpl : ∀ g ∈ m.globals.toList, g.kind = .plain)
    (hI : ∀ g ∈ m.globals.toList, ∀ c, g.init = some c →
      ∃ v, (Const.eval c : M Val) = pure v ∧ g.ty.storable = true ∧ g.ty.admits v = true)
    (hal : ∀ g ∈ m.globals.toList, g.blockAlign ≤ B) (L0 : Nat)
    (hB : L0 + gsum m.globals.toList ≤ B) :
    QT (fun s => liveBytes s.mem ≤ L0) (IR.initModule m : M Unit)
      (fun _ s => liveBytes s.mem ≤ L0 + gsum m.globals.toList) := by
  unfold IR.initModule
  dsimp only
  rw [← Array.forIn_toList]
  simp only [access_mem, memAccess]
  split
  · rename_i hl
    exfalso
    simp only [Module.launchOnly, hk, List.isEmpty_nil, Bool.not_true, Bool.false_or,
      Array.any_eq_true, bne_iff_ne, ne_eq] at hl
    obtain ⟨i, hi, hne⟩ := hl
    exact hne (hpl _ (Array.mem_toList_iff.2 (Array.getElem_mem hi)))
  -- the globals' blocks
  let all := m.globals.toList
  refine QT.bind (R := fun gs s => gs.toList.length = all.length ∧
      SizesOk (all.zip gs.toList) s.mem ∧ liveBytes s.mem ≤ L0 + gsum all) ?_ fun gs => ?_
  · refine ((QT.forIn_suffix (fun pre gs s => gs.toList.length = pre.length ∧
        SizesOk (pre.zip gs.toList) s.mem ∧ liveBytes s.mem ≤ L0 + gsum pre)
      all (fun pre x rest gs hsplit => ?_) all [] #[] rfl).pre
        (fun s hs => ⟨rfl, fun _ h => by simp at h, by simpa [gsum] using hs⟩))
    have hx : x ∈ all := hsplit ▸ List.mem_append_right _ (List.mem_cons_self ..)
    have hsum : gsum pre + x.ty.allocSize ≤ gsum all := by
      rw [← hsplit, gsum_append, gsum_cons]; omega
    have hall : gsum all = gsum m.globals.toList := rfl
    refine QT.chooseInt.bind fun c => ?_
    refine (QT.liftMem (Q := fun p s => (gs.push p).toList.length = (pre ++ [x]).length ∧
        SizesOk ((pre ++ [x]).zip (gs.push p).toList) s.mem ∧
        liveBytes s.mem ≤ L0 + gsum (pre ++ [x])) fun s hs => ?_).bind fun p =>
      QT.pure _ fun s h => ⟨_, rfl, h⟩
    obtain ⟨s₀, ⟨hlen, hsz, hlive⟩, rfl⟩ := hs
    obtain ⟨p, mm, e⟩ := allocGlobal_ok (HasTicks.bump s₀ .int).mem x.isConst c
      (x.isConst && x.unnamedAddr) x.space .all
      (show liveBytes s₀.mem + x.ty.allocSize ≤ B by omega) (hal x hx)
    rw [e]
    dsimp only
    obtain ⟨hp, -, -, y, hy⟩ := MemInvInitF4.allocGlobal_eq e
    unfold Mem.allocGlobal at e
    have hlb := liveBytes_alloc e
    simp only [↓reduceIte] at hlb
    refine ⟨by simp [hlen], fun z hz => ?_, ?_⟩
    · rw [Array.toList_push, List.zip_append (by simpa using hlen.symm)] at hz
      rcases List.mem_append.1 hz with hz | hz
      · exact SizesOk.alloc hsz e z hz
      · simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_singleton] at hz
        subst hz
        exact ⟨_, by rw [hp]; exact hy, rfl⟩
    · show liveBytes mm ≤ _
      have hb : (HasTicks.bump s₀ ChoiceKind.int).mem = s₀.mem := rfl
      have h0 : gsum [] = 0 := rfl
      rw [hlb, hb, gsum_append, gsum_cons, h0]
      omega
  -- code blocks: size 0, so the live bytes and the globals' sizes are kept
  let J : St → Prop := fun s => SizesOk (all.zip gs.toList) s.mem ∧ liveBytes s.mem ≤ L0 + gsum all
  have hb : ∀ s k, J s → J (HasTicks.bump s k) := fun s k h => h
  have hc : ∀ s c u l p mm, J s → s.mem.allocFunc c u l = .ok (p, mm) → J (s.setMem mm) := by
    intro s c u l p mm ⟨h1, h2⟩ e
    unfold Mem.allocFunc at e
    have := liveBytes_alloc e
    exact ⟨SizesOk.alloc h1 e, by show liveBytes mm ≤ _; simp at this; omega⟩
  refine QT.pre (P' := fun s => gs.toList.length = all.length ∧ J s) ?_ fun s h => h
  refine QT.pure_pre fun hlen => ?_
  refine (QT.allocCode hb (fun s c _ p mm => hc s c _ false p mm) _).bind fun funcs =>
    QT.pure_pre fun _ => ?_
  refine (QT.allocCode hb (fun s c _ p mm => hc s c _ false p mm) _).bind fun decls =>
    QT.pure_pre fun _ => ?_
  refine QT.bind (R := fun _ => J) ?_ fun bl => ?_
  · refine QT.forIn_list (fun _ => J) fun x _ b => ?_
    refine (QT.forIn_list (fun _ => J) fun l _ b' => ?_).bind fun r => QT.pure _ fun s h => h
    refine QT.chooseInt.bind fun c => ?_
    refine (QT.liftMem (Q := fun _ => J) fun s hs => ?_).bind fun p => QT.pure _ fun s h => h
    obtain ⟨s₀, h₀, rfl⟩ := hs
    obtain ⟨p, mm, h⟩ := Mem.allocFunc_ok (HasTicks.bump s₀ .int).mem c Bool.false Bool.true
    rw [h]
    exact hc _ _ _ _ _ _ (hb _ _ h₀) h
  refine QT.bind (R := fun _ => J) (QT.modify fun s hs => ?_) fun _ => ?_
  · exact hs
  refine (QT.forIn_list (fun _ => J) fun x hx b => ?_).bind fun _ =>
    QT.pure _ fun s h => h.2
  obtain ⟨hxg, -⟩ := List.of_mem_zip hx
  split
  · rename_i c hc'
    obtain ⟨v, hev, hst, had⟩ := hI x.1 hxg c hc'
    rw [hev, pure_bind]
    refine (QT.memWrite (Q := fun _ => J) fun s ⟨h1, h2⟩ => ?_).bind fun _ =>
      QT.pure _ fun s h => h
    obtain ⟨k, hk, hks⟩ := h1 x hx
    have e := initGlobal_ok hst hk had (by rw [hks]; exact Ty.storeSize_le_allocSize _)
    refine ⟨_, e, fun z hz => ?_, ?_⟩
    · obtain ⟨k', hk', hs'⟩ := h1 z hz
      exact ⟨k', by show Mem.meta? (s.mem.writeBytes _ _ _) _ = _; rw [meta?_initGlobal e]; exact hk', hs'⟩
    · show liveBytes (s.mem.writeBytes _ _ _) ≤ _; rw [liveBytes_initGlobal e]; exact h2
  · -- `init = none`: the environment's bytes, `[allocSize x i8]` over the whole block
    -- (LLVM2Lean `IR/Sem/Run.lean`, `Mem.initGlobal_ofEnv` `:57`)
    refine (QT.chooseEnvs (fun _ h => h) _).bind fun ks => ?_
    refine (QT.memWrite (Q := fun _ => J) fun s ⟨h1, h2⟩ => ?_).bind fun _ =>
      QT.pure _ fun s h => h
    obtain ⟨k, hk, hks⟩ := h1 x hx
    have e := Mem.initGlobal_ofEnv (n := x.1.ty.allocSize) ks hk (by rw [hks]; exact Nat.le_refl _)
    refine ⟨_, e, fun z hz => ?_, ?_⟩
    · obtain ⟨k', hk', hs'⟩ := h1 z hz
      exact ⟨k', by show Mem.meta? (s.mem.writeBytes _ _ _) _ = _; rw [meta?_initGlobal e]; exact hk', hs'⟩
    · show liveBytes (s.mem.writeBytes _ _ _) ≤ _; rw [liveBytes_initGlobal e]; exact h2


/-- `argvSetupL file` returns quietly when `len + 1 + 16` more bytes fit within `B`. -/
theorem argvSetupL_QT_live (file : String) (L : Nat)
    (hB : L + (file.toUTF8.toList.length + 1) + 16 ≤ B) :
    QT (fun s => liveBytes s.mem ≤ L) (argvSetupL file : M Val)
      (fun v _ => ∃ p, v = .ptr (.val p)) := by
  unfold argvSetupL
  refine QT.chooseInt.bind fun c => ?_
  refine (QT.liftMem (Q := fun _ s => liveBytes s.mem ≤ L + (file.toUTF8.toList.length + 1))
    fun s hs => ?_).bind fun str => ?_
  · obtain ⟨s₀, h₀, rfl⟩ := hs
    obtain ⟨p, mm, e⟩ := allocGlobal_ok (HasTicks.bump s₀ .int).mem false c false 0 .all
      (size := file.toUTF8.toList.length + 1) (align := 8)
      (show liveBytes s₀.mem + _ ≤ B by omega) (by decide)
    rw [e]
    unfold Mem.allocGlobal at e
    have := liveBytes_alloc e
    show liveBytes mm ≤ _
    simp only [↓reduceIte] at this
    have hb : (HasTicks.bump s₀ ChoiceKind.int).mem = s₀.mem := rfl
    rw [hb] at this; omega
  refine (QT.memWrite_ok (Q := fun _ s => liveBytes s.mem ≤ L + (file.toUTF8.toList.length + 1))
    fun s hs => ?_).bind fun _ => ?_
  · show liveBytes (Mem.writeBytes _ _ _ _) ≤ _
    unfold liveBytes Mem.occupied; exact hs
  refine QT.chooseInt.bind fun c => ?_
  refine (QT.liftMem (Q := fun _ s => True) fun s hs => ?_).bind fun arr => ?_
  · obtain ⟨s₀, h₀, rfl⟩ := hs
    obtain ⟨p, mm, e⟩ := allocGlobal_ok (HasTicks.bump s₀ .int).mem false c false 0 .all
      (size := 16) (align := 8) (show liveBytes s₀.mem + 16 ≤ B by omega) (by decide)
    rw [e]; trivial
  refine (QT.memWrite_ok (Q := fun _ _ => True) fun s hs => trivial).bind fun _ => ?_
  exact QT.pure _ fun _ _ => ⟨arr, rfl⟩

end

/-- **`main`'s set-up with `argc = 1` returns quietly** when the globals and `argv` fit:
`gsum + len + 17 ≤ B`, from a memory without live bytes. -/
theorem mainSetupL_QT_live {m : Module} (f : FnId) (file : String) (hk : m.kernels = [])
    (hpl : ∀ g ∈ m.globals.toList, g.kind = .plain)
    (hI : ∀ g ∈ m.globals.toList, ∀ c, g.init = some c →
      ∃ v, (haveI : Who := Who.main; (Const.eval c : M Val)) = pure v ∧ g.ty.storable = true ∧
        g.ty.admits v = true)
    (hal : ∀ g ∈ m.globals.toList, g.blockAlign ≤ B)
    (hB : gsum m.globals.toList + (file.toUTF8.toList.length + 1) + 16 ≤ B) :
    QT (fun s => liveBytes s.mem = 0) (mainSetupL m f file : M CallTarget)
      (fun c _ => ∃ p, c = ⟨.fn f, [.int 32 (.val 1), .ptr (.val p)], [], {}⟩) := by
  letI : Who := Who.main
  have h0 : 0 + gsum m.globals.toList ≤ B := by omega
  have hq := initModule_QT hk hpl hI hal 0 h0
  have ha := argvSetupL_QT_live file (0 + gsum m.globals.toList) (by omega)
  unfold mainSetupL
  refine (hq.pre fun s h => Nat.le_of_eq h).bind fun _ => ?_
  rw [bind_assoc]
  refine ha.bind fun v => ?_
  rw [pure_bind]
  exact QT.pure _ fun s ⟨p, hv⟩ => ⟨p, by subst hv; rfl⟩

theorem liveBytes_init : liveBytes St.init.mem = 0 := by
  have hz : ∀ r ∈ St.init.mem.occupied, r.size = 0 := fun r hr => by
    simp only [Mem.occupied, List.mem_map, List.mem_filter, Array.mem_toList_iff] at hr
    obtain ⟨a, ⟨ha, -⟩, rfl⟩ := hr
    have : a = BlockMeta.null := by simpa [St.init, Mem.empty] using ha
    subst this; rfl
  unfold liveBytes total
  generalize St.init.mem.occupied = l at hz
  induction l with
  | nil => rfl
  | cons r l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [hz r (List.mem_cons_self ..), ih fun r' h => hz r' (List.mem_cons_of_mem _ h)]

/-- `initModule`'s `.ret` form from the empty memory (the form `GlueF4.entry_main0_F4` takes). -/
theorem initModule_ret {m : Module} (hk : m.kernels = [])
    (hpl : ∀ g ∈ m.globals.toList, g.kind = .plain)
    (hI : ∀ g ∈ m.globals.toList, ∀ c, g.init = some c →
      ∃ v, (haveI : Who := Who.main; (Const.eval c : M Val)) = pure v ∧ g.ty.storable = true ∧
        g.ty.admits v = true)
    (hal : ∀ g ∈ m.globals.toList, g.blockAlign ≤ B) (hB : gsum m.globals.toList ≤ B) (o : Orc) :
    ∃ s1, (haveI : Who := Who.main; (initModule m : M Unit).run o { mem := Mem.empty }) =
      .ret [] (.ok (), s1) := by
  letI : Who := Who.main
  obtain ⟨u, s1, h, -⟩ := initModule_QT hk hpl hI hal 0 (by omega) o St.init
    (Nat.le_of_eq liveBytes_init)
  exact ⟨s1, h⟩

/-- `mainSetupL`'s `.ret` form from `St.init` (the form `GlueF4.entry_main_argc_F4` takes). -/
theorem mainSetupL_ret {m : Module} (f : FnId) (file : String) (hk : m.kernels = [])
    (hpl : ∀ g ∈ m.globals.toList, g.kind = .plain)
    (hI : ∀ g ∈ m.globals.toList, ∀ c, g.init = some c →
      ∃ v, (haveI : Who := Who.main; (Const.eval c : M Val)) = pure v ∧ g.ty.storable = true ∧
        g.ty.admits v = true)
    (hal : ∀ g ∈ m.globals.toList, g.blockAlign ≤ B)
    (hB : gsum m.globals.toList + (file.toUTF8.toList.length + 1) + 16 ≤ B) (o : Orc) :
    ∃ pl s1, (mainSetupL m f file : M CallTarget).run o St.init =
      .ret [] (.ok ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, s1) := by
  obtain ⟨c, s1, h, pl, rfl⟩ := mainSetupL_QT_live f file hk hpl hI hal hB o St.init liveBytes_init
  exact ⟨pl, s1, h⟩

end Equiv.Ops.InitModuleNoOom
