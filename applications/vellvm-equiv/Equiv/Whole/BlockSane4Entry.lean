import Equiv.Sim.BlockSane4
import Equiv.Ops.MemInvInitF4
import Equiv.Ops.MemInvInitF4Mod

/-!
# `BlockSane4` at F4's `@main` entry

The `hBK` premise of `RelF4.R_F4_main_entry0`, `RelF4.lock_main0_F4`/`lock_main_argc_F4` and
`GlueF4.e1ok_main0_F4`/`e1ok_main_argc_F4`: `BlockSane4 μ0 s1.mem` for
LLVM2Lean's state `s1` after `initModule` (`i32 main()`) or `mainSetupL` (`i32 main(i32, ptr)`).

Why it holds: every block of the set-up memory is sane, whatever the map (`AllSane`).
* `Mem.empty` has only the null block (`align = 1`, not hidden).
* `Mem.alloc` records the requested alignment and a visible block (`hidden` defaults to `false`):
  `AllSane.alloc` for a positive alignment.
* `initModule` (`MemInvInitF4L.initModule_run_inv`): one `allocGlobal` per global at
  `Global.blockAlign` (`GChain`), positive for a global `Corr` relates (`blockAlign_pos`: it has an
  initialiser, is not `odr` and not in a section, so its alignment is at least its type's ABI or
  preferred alignment, which is positive, `abiAlign_pos`/`prefAlign_pos`); the code blocks with
  alignment 1 (`FChain`); the initialisers write bytes only (`IChain`, records unchanged).
* `mainSetupL m f "todo"` (`mainSetupL_run_inv`): then `argv`'s two `allocGlobal`s at alignment 8
  and two byte writes.

Nothing hides a block before `@main` (no tail call has run), so the heap clauses (visible, and of
family `malloc`) hold trivially; in fact there is no heap block at
all: `allocGlobal` gives `.const`/`.global` blocks and `allocFunc` `.func` blocks
(`IR/Memory/Mem.lean:1882-1891`).

Results (for every map `μ0`, so the entry glue applies them at the `μ0` it picks):
* **`blockSane4_entry_main0`**, **`blockSane4_entry_argc`**: from `InF4 p`, `CorrP p m` and the
  run equation, as `GlueF4.entry_main0_F4`/`entry_main_argc_F4` state them.
* `allSane_initModule`, `allSane_mainSetupL`: the same from `heval` and positive `blockAlign`s.

**Status: proved** (no `sorry`; axioms propext, Classical.choice, Quot.sound).
-/

namespace Equiv.Whole.BlockSane4Entry

open LLVM2Lean FVM LLVM2Lean.IR
open Equiv.Ops.MemInvInitF4 (GChain FChain IChain)
open Equiv.Sim.BlockSane4 (BlockSane4)

/-! ## Every block sane -/

/-- Every block of `m` has a positive alignment, is visible, and is a `malloc` block if it is a
heap block (`BlockSane4`'s clause (c)). -/
def AllSane (m : Mem) : Prop := ∀ b k, m.meta? b = some k →
  0 < k.align ∧ k.hidden = false ∧ ∀ fam, k.kind = .heap fam → fam = .malloc

/-- **`AllSane` gives `BlockSane4` under every map.** -/
theorem AllSane.blockSane4 {m : Mem} (h : AllSane m) (μ : Equiv.Bridge.MemMap) : BlockSane4 μ m :=
  fun _ b _ k _ hk => ⟨(h b k hk).1, fun _ _ => (h b k hk).2.1, (h b k hk).2.2⟩

theorem allSane_empty : AllSane Mem.empty := by
  intro b k hk
  have : k = BlockMeta.null := by
    simp only [Mem.meta?, Mem.empty] at hk
    rcases b with _ | b
    · simpa using hk.symm
    · simp at hk
  subst this; exact ⟨by decide, rfl, fun _ h => by cases h⟩

/-- An allocation at a positive alignment, of a kind that is not a heap block of another family
than `malloc`, keeps `AllSane`. -/
theorem AllSane.alloc {m m' : Mem} (h : AllSane m) {size al c : Nat} {kind : Kind} {live : Live}
    {u l : Bool} {sp r} {cp : Bool} {q : Ptr} (hal : 0 < al)
    (hkind : ∀ fam, kind = .heap fam → fam = .malloc)
    (hL : m.alloc size al kind live c u l sp r cp = .ok (q, m')) : AllSane m' := by
  obtain ⟨x, -, rfl, rfl⟩ := Mem.alloc_eq_ok hL
  intro b k hk
  rw [Mem.meta?_push] at hk
  split at hk
  · cases hk; exact ⟨hal, rfl, hkind⟩
  · exact h b k hk

theorem AllSane.allocGlobal {m m' : Mem} (h : AllSane m) {size al c : Nat} {ro u : Bool}
    {sp : AddrSpace} {r : Region} {q : Ptr} (hal : 0 < al)
    (hL : m.allocGlobal size al ro c u sp r = .ok (q, m')) : AllSane m' := by
  unfold Mem.allocGlobal at hL
  exact h.alloc hal (fun _ hf => by split at hf <;> cases hf) hL

theorem AllSane.allocFunc {m m' : Mem} (h : AllSane m) {c : Nat} {u l : Bool} {q : Ptr}
    (hL : m.allocFunc c u l = .ok (q, m')) : AllSane m' := by
  unfold Mem.allocFunc at hL
  exact h.alloc Nat.one_pos (fun _ hf => by cases hf) hL

theorem AllSane.writeBytes {m : Mem} (h : AllSane m) (b : BlockId) (o : Nat) (bs : List Byte) :
    AllSane (m.writeBytes b o bs) := h

theorem AllSane.gchain {m m' : Mem} {gs : List Global} {ps : List Ptr} (hc : GChain m gs ps m')
    (h : AllSane m) (hal : ∀ g ∈ gs, 0 < g.blockAlign) : AllSane m' := by
  induction hc with
  | nil => exact h
  | cons c e _ ih =>
    exact ih (h.allocGlobal (hal _ List.mem_cons_self) e)
      (fun g hg => hal g (List.mem_cons_of_mem _ hg))

theorem AllSane.fchain {m m' : Mem} (hc : FChain m m') (h : AllSane m) : AllSane m' := by
  induction hc with
  | refl => exact h
  | step c u l p e _ ih => exact ih (h.allocFunc e)

theorem AllSane.ichain [Who] {m m' : Mem} {gps : List (Global × Ptr)} (hc : IChain m gps m')
    (h : AllSane m) : AllSane m' := fun b k hk => h b k (by rw [← hc.meta? b]; exact hk)

/-! ## Positive alignments of a global's block -/

theorem intAlign_pos (w : Nat) : 0 < intAlign w := by
  unfold intAlign; repeat (first | decide | split)

theorem layoutFields_align_ge (packed : Bool) :
    ∀ (ts : List Ty) (off al : Nat), al ≤ (Ty.layoutFields packed ts off al).2
  | [], _, _ => by simp [Ty.layoutFields]
  | t :: ts, off, al => by
    rw [Ty.layoutFields]
    exact Nat.le_trans (Nat.le_max_left _ _) (layoutFields_align_ge packed ts _ _)

/-- Every type's ABI alignment is positive. -/
theorem layout_align_pos : (t : Ty) → 0 < t.layout.align
  | .void => by simp [Ty.layout]
  | .int w => by simp only [Ty.layout]; exact intAlign_pos w
  | .byte w => by simp only [Ty.layout]; exact intAlign_pos w
  | .fp f => by simp only [Ty.layout]; cases f <;> decide
  | .ptr _ => by simp [Ty.layout]
  | .vec n t => by
    simp only [Ty.layout]; exact Nat.pos_of_isPowerOfTwo (Nat.isPowerOfTwo_nextPowerOfTwo _)
  | .arr n t => by simp only [Ty.layout]; exact layout_align_pos t
  | .struct packed fs => by
    simp only [Ty.layout]
    exact Nat.lt_of_lt_of_le Nat.one_pos (layoutFields_align_ge packed fs 0 1)

theorem abiAlign_pos (t : Ty) : 0 < t.abiAlign := layout_align_pos t

theorem prefAlign_pos : (t : Ty) → 0 < t.prefAlign
  | .arr _ e => by rw [Ty.prefAlign]; exact prefAlign_pos e
  | .struct p fs => by
    rw [Ty.prefAlign]; exact Nat.lt_of_lt_of_le (by decide) (Nat.le_max_left 8 _)
  | .void | .int _ | .byte _ | .fp _ | .ptr _ | .vec _ _ => by
    rw [Ty.prefAlign] <;> first | exact abiAlign_pos _ | simp

theorem globalAlign_pos (t : Ty) : 0 < t.globalAlign := by
  unfold Ty.globalAlign; split
  · decide
  · exact prefAlign_pos t

/-- **A defined global outside a section and not `odr` has a positive block alignment**, whatever
its `align`: it is raised to the type's ABI alignment, or is the target's preferred one. -/
theorem blockAlign_pos_of {g : Global} (hi : g.init.isSome = true) (ho : g.odr = false)
    (hs : g.inSection = false) : 0 < g.blockAlign := by
  unfold Global.blockAlign
  split
  · rw [hi, ho, hs]
    exact Nat.lt_of_lt_of_le (abiAlign_pos _) (Nat.le_max_right _ _)
  · rw [hi, ho]
    exact globalAlign_pos _

theorem forall2_mem_right {α β} {R : α → β → Prop} {as : List α} {bs : List β}
    (h : Equiv.Corr.Forall2 R as bs) {b : β} (hb : b ∈ bs) : ∃ a ∈ as, R a b := by
  induction h with
  | nil => cases hb
  | cons hr _ ih =>
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨a, ha, hr⟩ := ih hb; exact ⟨a, List.mem_cons_of_mem _ ha, hr⟩

/-- **The globals of a module `Corr` relates have positive block alignments** (`GlobalRel`: an
initialiser, not in a section, not `odr`). -/
theorem blockAlign_pos_corr {q : Vellvm.Syntax.CFG.mcfg Vellvm.Syntax.DynamicTypes.dtyp}
    {m : Module} (hC : Equiv.Corr.Corr q m) : ∀ g ∈ m.globals.toList, 0 < g.blockAlign := by
  intro gl hg
  obtain ⟨ws, hw⟩ := hC
  obtain ⟨g, -, hr⟩ := forall2_mem_right hw.globals hg
  obtain ⟨-, -, -, -, -, ⟨e, c, -, hc, -⟩, -, -, -, -, -, hs, ho⟩ := hr
  exact blockAlign_pos_of (by rw [hc]; rfl) ho hs

/-! ## The set-up runs -/

/-- **`initModule` from the empty memory ends with every block sane**, given the initialisers'
values (`heval`) and positive block alignments. -/
theorem allSane_initModule {m : Module}
    (heval : ∀ g ∈ m.globals.toList, ∀ c, g.init = some c →
      ∃ v, (letI : Who := Who.main; (Const.eval c : M Val)) = pure v)
    (hal : ∀ g ∈ m.globals.toList, 0 < g.blockAlign)
    {o : Orc} {s1 : St} {l : List Event}
    (hrun : (letI : Who := Who.main; (initModule m : M Unit)).run o { mem := Mem.empty } =
      .ret l (.ok (), s1)) :
    AllSane s1.mem := by
  letI : Who := Who.main
  obtain ⟨ps, mG, mC, hG, hF, -, hI⟩ := Equiv.Ops.MemInvInitF4.initModule_run_inv heval hrun
  exact ((allSane_empty.gchain hG hal).fchain hF).ichain hI

/-- **`mainSetupL m f "todo"` ends with every block sane** (`initModule`, then `argv`'s two
blocks at alignment 8). -/
theorem allSane_mainSetupL {m : Module}
    (heval : ∀ g ∈ m.globals.toList, ∀ c, g.init = some c →
      ∃ v, (letI : Who := Who.main; (Const.eval c : M Val)) = pure v)
    (hal : ∀ g ∈ m.globals.toList, 0 < g.blockAlign)
    {f : FnId} {o : Orc} {pl : Ptr} {s1 : St}
    (hrun : (Equiv.Sim.L.mainSetupL m f "todo" : M CallTarget).run o St.init =
      .ret [] (.ok ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, s1)) :
    AllSane s1.mem := by
  letI : Who := Who.main
  obtain ⟨ps, mG, mC, mI, hG, hF, -, hI, c, c2, str, m1, mB, h1, h2, hm⟩ :=
    Equiv.Ops.MemInvInitF4.mainSetupL_run_inv heval hrun
  have hI' : AllSane mI := ((allSane_empty.gchain hG hal).fchain hF).ichain hI
  rw [hm]
  exact ((hI'.allocGlobal (by decide) h1).writeBytes _ _ _ |>.allocGlobal (by decide) h2).writeBytes
    _ _ _

/-! ## The entry obligations -/

/-- **`BlockSane4` at `i32 main()`'s entry**: the `hBK` premise of
`lock_main0_F4`/`e1ok_main0_F4`, for every map, at `initModule`'s end state `s1`, as
`GlueF4.entry_main0_F4` gives it. -/
theorem blockSane4_entry_main0 {p : Equiv.Fragment.Prog} {m : Module}
    (hp : Equiv.Fragment.InF4 p) (hc : Equiv.Corr.CorrP p m) {o : Orc} {s1 : St}
    (hrun : (haveI : Who := Who.main; (initModule m : M Unit)).run o { mem := Mem.empty } =
      .ret [] (.ok (), s1))
    (μ0 : Equiv.Bridge.MemMap) : BlockSane4 μ0 s1.mem :=
  (allSane_initModule (Equiv.Ops.MemInvInitF4.heval_of (Equiv.Ops.MemInvInitF4.modF4_of_inF4 hp hc)) (blockAlign_pos_corr hc.1) hrun).blockSane4 μ0

/-- **`BlockSane4` at `i32 main(i32, ptr)`'s entry**: the `hBK` premise of
`lock_main_argc_F4`/`e1ok_main_argc_F4`, for every map, at `mainSetupL`'s end state `s1` (file
`"todo"`), as `GlueF4.entry_main_argc_F4` gives it. -/
theorem blockSane4_entry_argc {p : Equiv.Fragment.Prog} {m : Module}
    (hp : Equiv.Fragment.InF4 p) (hc : Equiv.Corr.CorrP p m) {f : FnId} {file : String}
    (hargv : file = "todo") {o : Orc} {pl : Ptr} {s1 : St}
    (hrun : (Equiv.Sim.L.mainSetupL m f file : M CallTarget).run o St.init =
      .ret [] (.ok ⟨.fn f, [.int 32 (.val 1), .ptr (.val pl)], [], {}⟩, s1))
    (μ0 : Equiv.Bridge.MemMap) : BlockSane4 μ0 s1.mem := by
  subst hargv
  exact (allSane_mainSetupL (Equiv.Ops.MemInvInitF4.heval_of (Equiv.Ops.MemInvInitF4.modF4_of_inF4 hp hc)) (blockAlign_pos_corr hc.1)
    hrun).blockSane4 μ0

end Equiv.Whole.BlockSane4Entry
