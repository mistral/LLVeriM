import Equiv.Whole.UBFreeVCGlobalArray

/-!
# `vc_global_array`, the `initModule` half

`initModule gaM` (`global_array.ll`: one writable global `@a = global [3 x i32] [10, 20, 30]`, one
function, no declaration) from `StartPre` ends, at every oracle and without failing, in `GAInit`
with no exit handler (`init_ga : InitGA`). With the call half (`UBFreeVCGlobalArray`), it closes
the rule-6 instance `vc_global_array`.

The proof is LLVM2Lean's B2 `Main.init_done` (`Tests/Bench/B2/Main.lean`, which equiv's lake does not
build, so it is adapted here rather than imported), for a writable global (`kind = .global`,
`align 4`, 12 bytes) instead of B2's 16-byte constant:

* `init_doneGA`: a total triple (`TST`) from `Start` to `InitDoneGA` (`GAInit` but for `Mem.Wf`).
  `@a`'s block is block 1 at a nonzero address (`Mem.place_spec`), and it cannot fail: the address
  `16` is admissible in the empty memory (`adm16`, `decide`). Code blocks are zero-sized
  (`Mem.allocFunc_ok`). The initialiser writes `bytes0` (`Mem.initGlobal`).
* `Mem.Wf` from `CallKept.wfK_initModule`, and no exit handler from `keeps_initModule`, conjoined
  by `triple_and_anyE`, as B2's `main_run` does. A `TST` is a `noUB` triple (`triple_noUB_of_ET`).
-/

namespace Equiv.Whole.UBFreeVC.GA

open Std.WP LLVM2Lean FVM LLVM2Lean.IR Equiv.Whole.UBFreeVC

set_option maxRecDepth 100000

section
variable {w : Who}

/-- `@a`'s initialiser. -/
abbrev c0 : Const := .arr (.int 32) [.int 32 10#32, .int 32 20#32, .int 32 30#32]

theorem globals_toList : gaM.globals.toList = [g0] := rfl
theorem g0_init : g0.init = some c0 := by decide +kernel
theorem c0_eval : c0.eval = (pure V0 : M Val) := by simp [Const.eval, Const.evalList]

end

section
variable [Who]

/-- `@a`'s block: 12 bytes, align 4, a writable global, alive, not hidden, at a nonzero address. -/
def GMeta (k : BlockMeta) : Prop :=
  k.size = 12 ∧ k.align = 4 ∧ k.kind = .global ∧ k.live = .alive ∧ k.hidden = false ∧ k.addr ≠ 0

/-- During initialisation, once `@a`'s block exists: its metadata, nothing written yet, nothing
active, no tag. -/
def InitPlaced (s : St) : Prop :=
  (∃ k, s.mem.meta? 1 = some k ∧ GMeta k) ∧ s.mem.contents = ∅ ∧ s.active = [] ∧ s.acts = [] ∧
    0 < s.nextAct ∧ s.tagged = false

/-- `InitPlaced`, with the address table set. -/
def InitTabled (s : St) : Prop := InitPlaced s ∧ s.addrs.globals = #[p1]

/-- The end of initialisation: `GAInit` but for `Mem.Wf`. -/
def InitDoneGA (s : St) : Prop :=
  (∃ k, s.mem.meta? 1 = some k ∧ GMeta k) ∧ s.mem.contents = Mem.writeList ∅ 1 0 bytes0 ∧
    s.active = [] ∧ s.acts = [] ∧ 0 < s.nextAct ∧ s.addrs.globals = #[p1] ∧ s.tagged = false

/-- The start of a run: an empty memory, nothing active, no activation, no tag. -/
def Start (s : St) : Prop :=
  s.mem = Mem.empty ∧ s.active = [] ∧ s.acts = [] ∧ 0 < s.nextAct ∧ s.tagged = false

end

section
variable {w : Who}

theorem start_init : Start St.init := ⟨rfl, rfl, rfl, Nat.one_pos, rfl⟩

theorem InitPlaced.allocFunc {s : St} {c : Nat} {u l : Bool} {p : Ptr} {mm : Mem} (h : InitPlaced s)
    (ha : s.mem.allocFunc c u l = .ok (p, mm)) : InitPlaced (s.setMem mm) := by
  obtain ⟨x, -, rfl, rfl⟩ := Mem.alloc_eq_ok ha
  obtain ⟨⟨k, hk, hb⟩, hc, ha', hacts, hn, ht⟩ := h
  have hlt : 1 < s.mem.blocks.size := Mem.meta?_lt hk
  refine ⟨⟨k, ?_, hb⟩, hc, ha', hacts, hn, ht⟩
  simp only [St.mem_setMem, Mem.meta?] at hk ⊢
  simp [Array.getElem?_push, Nat.ne_of_lt hlt, hk]

/-- The address `16` is admissible for `@a`'s block in the empty memory. -/
theorem adm16 :
    Layout.Admissible Mem.layout (Mem.empty.rivals .alive) g0.ty.allocSize (max g0.blockAlign 1) 16 := by
  decide

/-- **`initModule gaM` succeeds and ends in `InitDoneGA`**, at every oracle (B2's `init_done`). -/
theorem init_doneGA : TST Start (IR.initModule gaM) (fun _ s => InitDoneGA s) := by
  unfold IR.initModule
  have hl : gaM.launchOnly = false := by decide +kernel
  rw [ite_eq_right (by simp [hl])]
  dsimp only
  -- `@a`'s block: block 1, at a nonzero address
  refine TST.bind (R := fun gs s => gs = #[p1] ∧ InitPlaced s) ?_ fun gs => ?_
  · rw [← Array.forIn_toList, globals_toList, List.forIn_cons]
    refine TST.bind (R := fun r s => r = .yield #[p1] ∧ InitPlaced s) ?_ fun r => ?_
    · refine TST.chooseInt.bind fun c => ?_
      refine (TST.liftMem (Q := fun p s => p = p1 ∧ InitPlaced s) fun s hs => ?_).bind fun p =>
        TST.pure _ fun s ⟨hp, hs⟩ => ⟨by rw [hp]; rfl, hs⟩
      obtain ⟨s₀, ⟨hm, ha, hacts, hn, ht⟩, rfl⟩ := hs
      have hm' : (HasTicks.bump s₀ ChoiceKind.int).mem = Mem.empty := hm
      rw [hm']
      cases h : Mem.empty.allocGlobal g0.ty.allocSize g0.blockAlign g0.isConst c
        (g0.isConst && g0.unnamedAddr) g0.space with
      | error e =>
        obtain ⟨p, mm, h'⟩ := Mem.alloc_ok_of_admissible (kind := .global) c adm16
        exact absurd (h.symm.trans h') nofun
      | ok pm =>
        obtain ⟨q, mm⟩ := pm
        obtain ⟨x, hx, rfl, rfl⟩ := Mem.alloc_eq_ok h
        have hadm := Mem.place_spec Mem.Wf.empty.placed.marked hx
        refine ⟨rfl, ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩, rfl, ha, hacts, hn, ht⟩
        show BitVec.ofNat 64 x ≠ 0
        intro h0
        have h1 : (BitVec.ofNat 64 x).toNat = 0 := by rw [h0]; rfl
        have h2 := hadm.fits
        have h3 := hadm.nonnull
        have h4 := Mem.layout_top_le
        rw [BitVec.toNat_ofNat] at h1
        omega
    · refine TST.pure_pre fun hr => ?_
      subst hr
      simp only [List.forIn_nil]
      exact TST.pure _ fun s h => ⟨rfl, h⟩
  refine TST.pure_pre fun hgs => ?_
  subst hgs
  -- the function's and declarations' blocks keep block 1
  have hb : ∀ s k, InitPlaced s → InitPlaced (HasTicks.bump s k) := fun _ _ h => h
  have ha : ∀ s c u p mm, InitPlaced s → s.mem.allocFunc c u = .ok (p, mm) →
      InitPlaced (s.setMem mm) :=
    fun _ _ _ _ _ h hc => h.allocFunc hc
  refine (TST.allocCode hb (fun s c _ p mm => ha s c _ p mm) gaM.funcs.size).bind
    fun funcs => ?_
  refine TST.pure_pre fun _ => ?_
  refine (TST.allocCode hb (fun s c _ p mm => ha s c _ p mm) gaM.decls.size).bind
    fun decls => ?_
  refine TST.pure_pre fun _ => ?_
  -- block addresses
  refine TST.bind (R := fun _ s => InitPlaced s) ?_ fun bl => ?_
  · refine TST.forIn_list (fun _ s => InitPlaced s) fun x _ b => ?_
    refine (TST.forIn_list (fun _ s => InitPlaced s) fun l _ b' => ?_).bind fun r =>
      TST.pure _ fun s h => h
    refine TST.chooseInt.bind fun c => ?_
    refine (TST.liftMem (Q := fun _ s => InitPlaced s) fun s hs => ?_).bind fun p =>
      TST.pure _ fun s h => h
    obtain ⟨s₀, h₀, rfl⟩ := hs
    obtain ⟨p, mm, h⟩ := Mem.allocFunc_ok (HasTicks.bump s₀ .int).mem c Bool.false Bool.true
    rw [h]
    exact InitPlaced.allocFunc (s := HasTicks.bump s₀ .int) h₀ h
  -- the address table
  refine (TST.modify (Q := fun _ s => InitTabled s) fun s hs => ⟨hs, rfl⟩).bind fun _ => ?_
  -- the initialiser
  refine TST.bind (R := fun _ s => InitDoneGA s) ?_ fun _ => TST.pure _ fun _ h => h
  rw [show gaM.globals.toList.zip (#[p1] : Array Ptr).toList = [(g0, p1)] by
    rw [globals_toList]; rfl, List.forIn_cons]
  refine TST.bind (R := fun r s => r = .yield PUnit.unit ∧ InitDoneGA s) ?_ fun r => ?_
  · dsimp only
    rw [g0_init]
    dsimp only
    rw [c0_eval, pure_bind]
    refine (TST.memWrite (Q := fun _ s => InitDoneGA s) fun s hs => ?_).bind fun _ =>
      TST.pure _ fun _ h => ⟨rfl, h⟩
    obtain ⟨⟨⟨k, hk, hsz, hal, hkd, hlv, hhd, had⟩, hc, ha', hacts, hn, ht⟩, hgl⟩ := hs
    have hig : s.mem.initGlobal p1.blk g0.ty V0 = .ok (s.mem.writeBytes 1 0 bytes0) := by
      unfold Mem.initGlobal
      simp only [hk, hsz]
      rw [ite_eq_right (by decide), ite_eq_left (by decide)]
    rw [hig]
    exact ⟨⟨k, hk, hsz, hal, hkd, hlv, hhd, had⟩, by simp [Mem.writeBytes, hc], ha', hacts, hn, hgl, ht⟩
  · refine TST.pure_pre fun hr => ?_
    subst hr
    simp only [List.forIn_nil]
    exact TST.pure _ fun _ h => h

end

/-- `Mem.Wf` through `initModule gaM` (`CallKept.wfK_initModule`). -/
theorem wfGA : (letI : Who := Who.main; CallKept.KT (fun s => s.mem.Wf) (IR.initModule gaM : M Unit)
    (fun _ s => s.mem.Wf)) := by
  letI : Who := Who.main
  exact CallKept.wfK_initModule gaM

/-- No exit handler is registered by `initModule gaM` (`keeps_initModule`). -/
theorem handlersGA : (letI : Who := Who.main; Triple (IR.initModule gaM : M Unit)
    (fun _ s _ => s.atexit.handlers = []) (fun _ _ s _ => s.atexit.handlers = []) anyE) := by
  letI : Who := Who.main
  exact (preserves_of_fixes (keeps_initModule gaM) (·.handlers = [])).triple

/-- **The `initModule` half of `vc_global_array`**: from `StartPre`, `initModule gaM` ends without
UB in `GAInit` with no exit handler. `init_doneGA` (a total triple, so a `noUB` one), `Mem.Wf` from
`CallKept.wfK_initModule` (`wfGA`) and the handlers from `keeps_initModule` (`handlersGA`). -/
theorem init_ga : InitGA := by
  letI : Who := Who.main
  have hd : TST (fun s => s = St.init) (IR.initModule gaM : M Unit) (fun _ s => InitDoneGA s) :=
    init_doneGA.pre fun s hs => hs ▸ start_init
  have hd' := triple_noUB_of_ET _ _ _ _ hd
  have hw : Triple (IR.initModule gaM : M Unit) (fun _ s _ => s = St.init)
      (fun _ _ s _ => s.mem.Wf) anyE :=
    ⟨fun o s h0 hs => wfGA.le_wp o s h0 (show s.mem.Wf by subst hs; exact Mem.Wf.empty)⟩
  have hh : Triple (IR.initModule gaM : M Unit) (fun _ s _ => s = St.init)
      (fun _ _ s _ => s.atexit.handlers = []) anyE :=
    ⟨fun o s h0 hs => handlersGA.le_wp o s h0 (show s.atexit.handlers = [] by subst hs; rfl)⟩
  have hall := triple_and_anyE (triple_and_anyE hd' hw) hh
  refine ⟨fun o s h0 hp => ?_⟩
  have hs : s = St.init := hp.2
  refine Triple.entails_wp_of_pre_post hall (fun _ _ _ h => h) ?_ o s h0 hs
  intro _ _ s _ h
  obtain ⟨⟨⟨⟨k, hk, hsz, hal, hkd, hlv, hhd, had⟩, hc, ha, hacts, hn, hgl, ht⟩, hW⟩, hH⟩ := h
  exact ⟨⟨⟨k, hk, hsz, hal, hkd, hlv, hhd, had⟩, hc, ha, hacts, hn, hgl, ht, hW⟩, hH⟩

/-- **Rule 6, instance**: `VC` on `global_array.ll`. -/
theorem vc_global_array : vc_global_array_stmt := vc_global_array_of_init init_ga

/-- With soundness: `UBFreeL` on `global_array.ll`. -/
theorem ubfree_global_array : UBFreeF4Examples.ubfree_global_array_stmt :=
  ubfree_global_array_of_init init_ga

end Equiv.Whole.UBFreeVC.GA
