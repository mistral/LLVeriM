import Equiv.Whole.StartLinkExtra
import Equiv.Whole.StartLinkInit
import Equiv.Whole.StartLinkWfProof

/-!
# the step kit shared by the start link's step arms

The arms
of `stepSim_stmt` (`StartLinkRel`) compare one unlinked step program with the linked one at
`StRen`-related states. This file gives the relational kit they share, over `StRen` only: no start
frame `sf`, no `MRel`/`StackRel` (the arms wrap those themselves).

## K1: `RRAt` / `RR`, the relational simulation over `StRen`

`RRAt I c k δ startFn oU oL Rv x y Z sU sL` (the states pinned): a halting unlinked run of `x` at
`oU` from `sU` has a linked run of `y` at `oL` from `sL` with **the same events**, results related
by `ExRel Rv` (values by `Rv`, errors **equal**), and end states `StRen`-related for some new cells
`Z'` (address-free form, option (4): no address set), with the side invariant `I` (`SInv`;
`SInv.top` when none is needed; the pinned `Z` is carried for the rules only);
a diverging unlinked run has the same divergence on the linked side. `RR` is `RRAt` at every
`StRen`-related pair satisfying `I`.

The oracle side is no part of `RR`: rules that draw take `OrcRel k pl oU oL` (and "no placement at
that index") as premises; `pure`/`get`/`modify`/`memRead`/`memWrite`/`liftMem` need neither.

Rules: `bind`, `pure`, `throw`, `map`, `ite`, `mono`, `congr` (pinned only), `get_bind`,
`getAddrs_bind`, `liftExcept`, `memRead`, `memWrite`, `liftMem`, `modify`; `StRen.setMem` moves
`StRen` along a `MemRen` of the two new memories.

## K2: the linked module extends the unlinked one

`ext_of_link`: `Start.link m sc = .ok lm` and `StartLinkWf.Shape m` give `StartLinkWf.Ext m lm`
(globals, declarations, definitions of `m` at the same index of `lm`), from
`StartLinkInit.link_eq`, `StartLinkWf.linkWith_eq` and `StartLinkWf.LExt.ext`. `ext_of_F4` from
`InF4 p` and `CorrP p m` (`shape_of_F6fr`).

## K3: operands under the renaming

`rr_constEval`, `rr_opdEval`, `rr_opdEvalList`: an F4 operand (`Equiv.Corr.opdL4`) whose globals are
below `c.g` (`constG`; `constG_of_wf` from `Const.wf m` at `c.g = m.globals.size`, which
`Cut.ofLink` has by definition) evaluates to the renamed value (`renVal c.ren`) in the renamed
environment, through `StRen.globals`' prefix (`StRen.global_get`).
-/

namespace Equiv.Whole.StartLinkRel
open LLVM2Lean FVM LLVM2Lean.IR
open Equiv.Whole.StartLinkRen
set_option autoImplicit false

/-! ## K1: the relational kit -/

/-- A side invariant of the two states (and the current cells and address set). -/
abbrev SInv := List (BlockId × Nat) → St → St → Prop

/-- The trivial side invariant. -/
def SInv.top : SInv := fun _ _ _ => True

/-- **`x` and `y` related at the pinned states** (module docstring). -/
def RRAt {α β : Type} (I : SInv) (c : Cut) (k : Off) (δ : Nat) (startFn : FnId) (oU oL : Orc)
    (Rv : α → β → Prop) (x : M α) (y : M β) (_Z : List (BlockId × Nat))
    (sU sL : St) : Prop :=
  (∀ l r t, x.run oU sU = .ret l (r, t) →
    ∃ Z' r' t', y.run oL sL = .ret l (r', t') ∧ ExRel Rv r r' ∧
      StRen c k δ Z' startFn t t' ∧ I Z' t t') ∧
  (∀ d, x.run oU sU = .div d → y.run oL sL = .div d)

/-- **`x` and `y` related at every `StRen`-related pair satisfying `I`**. -/
def RR {α β : Type} (I : SInv) (c : Cut) (k : Off) (δ : Nat) (startFn : FnId) (oU oL : Orc)
    (Rv : α → β → Prop) (x : M α) (y : M β) : Prop :=
  ∀ Z sU sL, StRen c k δ Z startFn sU sL → I Z sU sL →
    RRAt I c k δ startFn oU oL Rv x y Z sU sL

theorem T_prepend_eq_div {E α : Type} {l : List E} {y : T E α} {d : Str E}
    (h : T.prepend l y = .div d) : ∃ d', y = .div d' ∧ d = Str.prepend l d' := by
  cases y with
  | ret l' a => cases h
  | div s => exact ⟨s, rfl, by cases h; rfl⟩

section K1
variable {I : SInv} {c : Cut} {k : Off} {δ : Nat} {startFn : FnId} {oU oL : Orc}

/-- `RRAt` reads only the two runs at the pinned states. -/
theorem RRAt.congr {α β : Type} {Rv : α → β → Prop} {x x' : M α} {y y' : M β}
    {Z : List (BlockId × Nat)} {sU sL : St}
    (hx : x'.run oU sU = x.run oU sU) (hy : y'.run oL sL = y.run oL sL)
    (h : RRAt I c k δ startFn oU oL Rv x y Z sU sL) :
    RRAt I c k δ startFn oU oL Rv x' y' Z sU sL := by
  refine ⟨fun l r t hr => ?_, fun d hd => ?_⟩
  · rw [hx] at hr; rw [hy]; exact h.1 l r t hr
  · rw [hx] at hd; rw [hy]; exact h.2 d hd

theorem RRAt.mono {α β : Type} {Rv Rw : α → β → Prop} {x : M α} {y : M β}
    {Z : List (BlockId × Nat)} {sU sL : St}
    (h : RRAt I c k δ startFn oU oL Rv x y Z sU sL) (hw : ∀ a b, Rv a b → Rw a b) :
    RRAt I c k δ startFn oU oL Rw x y Z sU sL := by
  refine ⟨fun l r t hr => ?_, h.2⟩
  obtain ⟨Z', r', t', hy, hR, hs, hI⟩ := h.1 l r t hr
  refine ⟨Z', r', t', hy, ?_, hs, hI⟩
  cases r <;> cases r' <;> simp only [ExRel] at hR ⊢
  all_goals first | exact hR | exact hR.elim | exact hw _ _ hR

theorem RRAt.bind {α β γ ε : Type} {Rv : α → β → Prop} {Rw : γ → ε → Prop} {x : M α} {y : M β}
    {f : α → M γ} {g : β → M ε} {Z : List (BlockId × Nat)} {sU sL : St}
    (hx : RRAt I c k δ startFn oU oL Rv x y Z sU sL)
    (hf : ∀ a b Z' t t', Rv a b → StRen c k δ Z' startFn t t' → I Z' t t' →
      RRAt I c k δ startFn oU oL Rw (f a) (g b) Z' t t') :
    RRAt I c k δ startFn oU oL Rw (x >>= f) (y >>= g) Z sU sL := by
  constructor
  · intro l r t h
    cases hxr : x.run oU sU with
    | div d => rw [SemM.run_bind_div hxr] at h; cases h
    | ret l1 p =>
      obtain ⟨r1, t1⟩ := p
      obtain ⟨Z1, r1', t1', hy, hR, hs1, hI1⟩ := hx.1 l1 r1 t1 hxr
      cases r1 with
      | error e =>
        cases r1' with
        | ok _ => exact hR.elim
        | error e' =>
          rw [SemM.run_bind_error hxr] at h; cases h
          exact ⟨Z1, _, _, SemM.run_bind_error hy, hR, hs1, hI1⟩
      | ok a =>
        cases r1' with
        | error _ => exact hR.elim
        | ok b =>
          rw [SemM.run_bind_ok hxr] at h
          obtain ⟨l2, h2, rfl⟩ := T.prepend_eq_ret h
          obtain ⟨Z2, r2, t2, hg, hR2, hs2, hI2⟩ := (hf a b Z1 t1 t1' hR hs1 hI1).1 l2 r t h2
          exact ⟨Z2, r2, t2, by rw [SemM.run_bind_ok hy, hg]; rfl, hR2, hs2, hI2⟩
  · intro d h
    cases hxr : x.run oU sU with
    | div d0 =>
      rw [SemM.run_bind_div hxr] at h; cases h
      exact SemM.run_bind_div (hx.2 _ hxr)
    | ret l1 p =>
      obtain ⟨r1, t1⟩ := p
      obtain ⟨Z1, r1', t1', hy, hR, hs1, hI1⟩ := hx.1 l1 r1 t1 hxr
      cases r1 with
      | error e => rw [SemM.run_bind_error hxr] at h; cases h
      | ok a =>
        cases r1' with
        | error _ => exact hR.elim
        | ok b =>
          rw [SemM.run_bind_ok hxr] at h
          obtain ⟨d', h2, rfl⟩ := T_prepend_eq_div h
          rw [SemM.run_bind_ok hy, (hf a b Z1 t1 t1' hR hs1 hI1).2 d' h2]; rfl

theorem RRAt.pure {α β : Type} {Rv : α → β → Prop} {a : α} {b : β}
    {Z : List (BlockId × Nat)} {sU sL : St} (h : Rv a b)
    (hs : StRen c k δ Z startFn sU sL) (hI : I Z sU sL) :
    RRAt I c k δ startFn oU oL Rv (Pure.pure a : M α) (Pure.pure b) Z sU sL := by
  refine ⟨fun l r t hx => ?_, fun d hx => ?_⟩
  · rw [SemM.run_pure] at hx; cases hx
    exact ⟨Z, _, _, SemM.run_pure _ _ _, h, hs, hI⟩
  · rw [SemM.run_pure] at hx; cases hx

theorem RRAt.throw {α β : Type} {Rv : α → β → Prop} (e : Outcome)
    {Z : List (BlockId × Nat)} {sU sL : St}
    (hs : StRen c k δ Z startFn sU sL) (hI : I Z sU sL) :
    RRAt I c k δ startFn oU oL Rv (throw e : M α) (throw e : M β) Z sU sL := by
  refine ⟨fun l r t hx => ?_, fun d hx => ?_⟩
  · rw [SemM.run_throw] at hx; cases hx
    exact ⟨Z, _, _, SemM.run_throw _ _ _, rfl, hs, hI⟩
  · rw [SemM.run_throw] at hx; cases hx

theorem RRAt.emit (ev : Event) {Z : List (BlockId × Nat)} {sU sL : St}
    (hs : StRen c k δ Z startFn sU sL) (hI : I Z sU sL) :
    RRAt I c k δ startFn oU oL (fun _ _ => True) (SemM.emit ev : M Unit) (SemM.emit ev) Z sU sL := by
  refine ⟨fun l r t hx => ?_, fun d hx => ?_⟩
  · rw [SemM.run_emit] at hx; cases hx
    exact ⟨Z, _, _, SemM.run_emit _ _ _, trivial, hs, hI⟩
  · rw [SemM.run_emit] at hx; cases hx

theorem RRAt.liftExcept {α β : Type} {Rv : α → β → Prop} {a : Except Outcome α}
    {b : Except Outcome β} {Z : List (BlockId × Nat)} {sU sL : St}
    (h : ExRel Rv a b) (hs : StRen c k δ Z startFn sU sL) (hI : I Z sU sL) :
    RRAt I c k δ startFn oU oL Rv (IR.liftExcept a : M α) (IR.liftExcept b) Z sU sL := by
  refine ⟨fun l r t hx => ?_, fun d hx => ?_⟩
  · rw [run_liftExcept] at hx; cases hx
    exact ⟨Z, _, _, run_liftExcept _ _ _, h, hs, hI⟩
  · rw [run_liftExcept] at hx; cases hx

theorem RRAt.get_bind {γ ε : Type} {Rw : γ → ε → Prop} {f : St → M γ} {g : St → M ε}
    {Z : List (BlockId × Nat)} {sU sL : St}
    (h : RRAt I c k δ startFn oU oL Rw (f sU) (g sL) Z sU sL) :
    RRAt I c k δ startFn oU oL Rw (get >>= f) (get >>= g) Z sU sL :=
  h.congr (by rw [SemM.run_bind_ok (run_get oU sU), T.prepend_nil])
    (by rw [SemM.run_bind_ok (run_get oL sL), T.prepend_nil])

theorem RRAt.getAddrs_bind {γ ε : Type} {Rw : γ → ε → Prop} {f : Addrs → M γ}
    {g : Addrs → M ε} {Z : List (BlockId × Nat)} {sU sL : St}
    (h : RRAt I c k δ startFn oU oL Rw (f sU.addrs) (g sL.addrs) Z sU sL) :
    RRAt I c k δ startFn oU oL Rw (getAddrs >>= f) (getAddrs >>= g) Z sU sL := by
  have hU : (getAddrs : M Addrs).run oU sU = .ret [] (.ok sU.addrs, sU) := rfl
  have hL : (getAddrs : M Addrs).run oL sL = .ret [] (.ok sL.addrs, sL) := rfl
  exact h.congr (by rw [SemM.run_bind_ok hU, T.prepend_nil])
    (by rw [SemM.run_bind_ok hL, T.prepend_nil])

theorem RRAt.memRead {α β : Type} {Rv : α → β → Prop} {fU : Mem → Except Outcome α}
    {fL : Mem → Except Outcome β} {Z : List (BlockId × Nat)} {sU sL : St}
    (h : ExRel Rv (fU sU.mem) (fL sL.mem)) (hs : StRen c k δ Z startFn sU sL)
    (hI : I Z sU sL) :
    RRAt I c k δ startFn oU oL Rv (memRead fU) (memRead fL) Z sU sL := by
  refine ⟨fun l r t hx => ?_, fun d hx => ?_⟩
  · rw [run_memRead] at hx; cases hx
    exact ⟨Z, _, _, run_memRead _ _ _, h, hs, hI⟩
  · rw [run_memRead] at hx; cases hx

/-- `StRen` moves along a `MemRen` of the two new memories (`setMem` changes nothing else); the
new exception cells are a subset of the old ones (`zArgv_mono`: no memory law grows `Z`). -/
theorem StRen.setMem {Z Z' : List (BlockId × Nat)} {sU sL : St}
    {mU mL : Mem} (h : StRen c k δ Z startFn sU sL)
    (hm : MemRen c.ren δ c.extra Z' mU mL) (hZ : ∀ x ∈ Z', x ∈ Z) :
    StRen c k δ Z' startFn (sU.setMem mU) (sL.setMem mL) :=
  ⟨hm, zArgv_mono h.zArgv hZ, h.tickI, h.tickE, h.globals, h.funcs, h.decls, h.blocks, h.named,
    h.named_extra, h.optL, h.errnoU, h.errnoL, h.active, h.acts, h.mark_ge, h.eh, h.atexit,
    h.nextAct, h.tagged, h.envHeld, h.envKept, h.deferWhy, h.spawned, h.os⟩

theorem RRAt.memWrite {fU fL : Mem → Except Outcome Mem}
    {Z : List (BlockId × Nat)} {sU sL : St}
    (h : ExRel (fun mU mL => ∃ Z', StRen c k δ Z' startFn (sU.setMem mU) (sL.setMem mL) ∧
      I Z' (sU.setMem mU) (sL.setMem mL)) (fU sU.mem) (fL sL.mem))
    (hs : StRen c k δ Z startFn sU sL) (hI : I Z sU sL) :
    RRAt I c k δ startFn oU oL (fun _ _ => True) (memWrite fU) (memWrite fL) Z sU sL := by
  refine ⟨fun l r t hx => ?_, fun d hx => ?_⟩
  · rw [run_memWrite] at hx
    rw [run_memWrite]
    cases hU : fU sU.mem with
    | error e =>
      rw [hU] at hx h; cases hx
      cases hL : fL sL.mem with
      | error e' => rw [hL] at h; exact ⟨Z, _, _, rfl, h, hs, hI⟩
      | ok _ => rw [hL] at h; exact h.elim
    | ok mU =>
      rw [hU] at hx h; cases hx
      cases hL : fL sL.mem with
      | error e' => rw [hL] at h; exact h.elim
      | ok mL =>
        rw [hL] at h
        obtain ⟨Z', hs', hI'⟩ := h
        exact ⟨Z', _, _, rfl, trivial, hs', hI'⟩
  · rw [run_memWrite] at hx; split at hx <;> cases hx

theorem RRAt.liftMem {α β : Type} {Rv : α → β → Prop} {fU : Mem → Except Outcome (α × Mem)}
    {fL : Mem → Except Outcome (β × Mem)} {Z : List (BlockId × Nat)}
    {sU sL : St}
    (h : ExRel (fun pU pL => Rv pU.1 pL.1 ∧ ∃ Z',
      StRen c k δ Z' startFn (sU.setMem pU.2) (sL.setMem pL.2) ∧
      I Z' (sU.setMem pU.2) (sL.setMem pL.2)) (fU sU.mem) (fL sL.mem))
    (hs : StRen c k δ Z startFn sU sL) (hI : I Z sU sL) :
    RRAt I c k δ startFn oU oL Rv (liftMem fU) (liftMem fL) Z sU sL := by
  refine ⟨fun l r t hx => ?_, fun d hx => ?_⟩
  · rw [run_liftMem] at hx
    rw [run_liftMem]
    cases hU : fU sU.mem with
    | error e =>
      rw [hU] at hx h; cases hx
      cases hL : fL sL.mem with
      | error e' => rw [hL] at h; exact ⟨Z, _, _, rfl, h, hs, hI⟩
      | ok _ => rw [hL] at h; exact h.elim
    | ok pU =>
      obtain ⟨a, mU⟩ := pU
      rw [hU] at hx h; cases hx
      cases hL : fL sL.mem with
      | error e' => rw [hL] at h; exact h.elim
      | ok pL =>
        obtain ⟨b, mL⟩ := pL
        rw [hL] at h
        obtain ⟨hR, Z', hs', hI'⟩ := h
        exact ⟨Z', _, _, rfl, hR, hs', hI'⟩
  · rw [run_liftMem] at hx; split at hx <;> cases hx

theorem RRAt.modify {fU fL : St → St} {Z : List (BlockId × Nat)}
    {sU sL : St} (h : ∃ Z', StRen c k δ Z' startFn (fU sU) (fL sL) ∧ I Z' (fU sU) (fL sL)) :
    RRAt I c k δ startFn oU oL (fun _ _ => True) (modify fU : M Unit) (modify fL) Z sU sL := by
  refine ⟨fun l r t hx => ?_, fun d hx => ?_⟩
  · rw [run_modify] at hx; cases hx
    obtain ⟨Z', hs', hI'⟩ := h
    exact ⟨Z', _, _, run_modify _ _ _, trivial, hs', hI'⟩
  · rw [run_modify] at hx; cases hx

/-! ### The unpinned rules -/

theorem RR.mono {α β : Type} {Rv Rw : α → β → Prop} {x : M α} {y : M β}
    (h : RR I c k δ startFn oU oL Rv x y) (hw : ∀ a b, Rv a b → Rw a b) :
    RR I c k δ startFn oU oL Rw x y :=
  fun Z sU sL hs hI => (h Z sU sL hs hI).mono hw

theorem RR.bind {α β γ ε : Type} {Rv : α → β → Prop} {Rw : γ → ε → Prop} {x : M α} {y : M β}
    {f : α → M γ} {g : β → M ε} (hx : RR I c k δ startFn oU oL Rv x y)
    (hf : ∀ a b, Rv a b → RR I c k δ startFn oU oL Rw (f a) (g b)) :
    RR I c k δ startFn oU oL Rw (x >>= f) (y >>= g) :=
  fun Z sU sL hs hI => (hx Z sU sL hs hI).bind
    fun a b Z' t t' hR hs' hI' => hf a b hR Z' t t' hs' hI'

theorem RR.pure {α β : Type} {Rv : α → β → Prop} {a : α} {b : β} (h : Rv a b) :
    RR I c k δ startFn oU oL Rv (Pure.pure a : M α) (Pure.pure b) :=
  fun _ _ _ hs hI => RRAt.pure h hs hI

theorem RR.throw {α β : Type} {Rv : α → β → Prop} (e : Outcome) :
    RR I c k δ startFn oU oL Rv (throw e : M α) (throw e : M β) :=
  fun _ _ _ hs hI => RRAt.throw e hs hI

theorem RR.emit (ev : Event) :
    RR I c k δ startFn oU oL (fun _ _ => True) (SemM.emit ev : M Unit) (SemM.emit ev) :=
  fun _ _ _ hs hI => RRAt.emit ev hs hI

theorem RR.map {α β γ ε : Type} {Rv : α → β → Prop} {Rw : γ → ε → Prop} {x : M α} {y : M β}
    {f : α → γ} {g : β → ε} (hx : RR I c k δ startFn oU oL Rv x y)
    (hfg : ∀ a b, Rv a b → Rw (f a) (g b)) :
    RR I c k δ startFn oU oL Rw (f <$> x) (g <$> y) := by
  rw [← bind_pure_comp, ← bind_pure_comp]
  exact RR.bind hx fun a b h => RR.pure (hfg a b h)

/-- Case split on a decidable proposition the two sides agree on. -/
theorem RR.ite {α β : Type} {Rv : α → β → Prop} {p : Prop} [Decidable p] {x x' : M α}
    {y y' : M β} (h1 : p → RR I c k δ startFn oU oL Rv x y)
    (h2 : ¬p → RR I c k δ startFn oU oL Rv x' y') :
    RR I c k δ startFn oU oL Rv (if p then x else x') (if p then y else y') := by
  split
  · exact h1 ‹p›
  · exact h2 ‹¬p›

theorem RR.get_bind {γ ε : Type} {Rw : γ → ε → Prop} {f : St → M γ} {g : St → M ε}
    (h : ∀ Z sU sL, StRen c k δ Z startFn sU sL → I Z sU sL →
      RRAt I c k δ startFn oU oL Rw (f sU) (g sL) Z sU sL) :
    RR I c k δ startFn oU oL Rw (get >>= f) (get >>= g) :=
  fun Z sU sL hs hI => RRAt.get_bind (h Z sU sL hs hI)

theorem RR.getAddrs_bind {γ ε : Type} {Rw : γ → ε → Prop} {f : Addrs → M γ}
    {g : Addrs → M ε}
    (h : ∀ Z sU sL, StRen c k δ Z startFn sU sL → I Z sU sL →
      RRAt I c k δ startFn oU oL Rw (f sU.addrs) (g sL.addrs) Z sU sL) :
    RR I c k δ startFn oU oL Rw (getAddrs >>= f) (getAddrs >>= g) :=
  fun Z sU sL hs hI => RRAt.getAddrs_bind (h Z sU sL hs hI)

end K1

/-! ## K2: the linked module extends the unlinked one -/

/-- **`lm` extends `m`** (globals, declarations, definitions at the same index). -/
theorem ext_of_link {m lm : Module} {sc : Bool} (h : Start.link m sc = .ok lm)
    (hS : StartLinkWf.Shape m) : StartLinkWf.Ext m lm := by
  obtain ⟨main, start, rfl⟩ := StartLinkInit.link_eq h
  rw [StartLinkWf.linkWith_eq hS]
  exact StartLinkWf.LExt.ext

/-- `ext_of_link` for an F4 program. -/
theorem ext_of_F4 {p : Equiv.Fragment.Prog} {m lm : Module} {sc : Bool}
    (hp : Equiv.Fragment.InF4 p) (hc : Equiv.Corr.CorrP p m) (h : Start.link m sc = .ok lm) :
    StartLinkWf.Ext m lm :=
  ext_of_link h (StartLinkWf.shape_of_F6fr hp.inF5.inF6.inF6fr hc.1)

/-! ## K3: operands under the renaming -/

theorem Cut.ren_zero (c : Cut) : c.ren 0 = 0 := by simp [Cut.ren]

mutual
/-- Every global a constant names is below `n`. -/
def constG (n : Nat) : Const → Bool
  | .global g _ => decide (g < n)
  | .vec _ cs => constGL n cs
  | .arr _ cs => constGL n cs
  | .struct _ cs => constGL n cs
  | _ => true
/-- `constG` of every constant of a list. -/
def constGL (n : Nat) : List Const → Bool
  | [] => true
  | c :: cs => constG n c && constGL n cs
end

/-- `constG` of an operand (a local has none). -/
def opdG (n : Nat) : Opd → Bool
  | .loc _ => true
  | .const c => constG n c

mutual
/-- A well-formed constant names globals of the module only. -/
theorem constG_of_wf (m : Module) : ∀ cst : Const, Const.wf m cst = true →
    constG m.globals.size cst = true
  | .int _ _, _ => by simp [constG]
  | .poison _, _ => by simp [constG]
  | .undef _, _ => by simp [constG]
  | .null _, _ => by simp [constG]
  | .zero _, _ => by simp [constG]
  | .global g as, h => by
    simp only [Const.wf, Bool.and_eq_true, decide_eq_true_eq] at h
    simp [constG, h.1]
  | .func _, _ => by simp [constG]
  | .extern _, _ => by simp [constG]
  | .blockaddr _ _, _ => by simp [constG]
  | .vec _ cs, h => by
    simp only [Const.wf, Bool.and_eq_true] at h
    simp only [constG]; exact constGL_of_allOfTy m _ cs h.2
  | .arr _ cs, h => by
    simp only [Const.wf, Bool.and_eq_true] at h
    simp only [constG]; exact constGL_of_allOfTy m _ cs h.2
  | .struct _ cs, h => by
    simp only [Const.wf] at h
    simp only [constG]; exact constGL_of_allWf m cs h
  | .bin .., _ => by simp [constG]
  | .cast .., _ => by simp [constG]
  | .gep .., _ => by simp [constG]
theorem constGL_of_allOfTy (m : Module) (t : Ty) : ∀ cs : List Const,
    Const.allOfTy m t cs = true → constGL m.globals.size cs = true
  | [], _ => by simp [constGL]
  | c :: cs, h => by
    simp only [Const.allOfTy, Bool.and_eq_true] at h
    simp only [constGL, Bool.and_eq_true]
    exact ⟨constG_of_wf m c h.1.1, constGL_of_allOfTy m t cs h.2⟩
theorem constGL_of_allWf (m : Module) : ∀ cs : List Const,
    Const.allWf m cs = true → constGL m.globals.size cs = true
  | [], _ => by simp [constGL]
  | c :: cs, h => by
    simp only [Const.allWf, Bool.and_eq_true] at h
    simp only [constGL, Bool.and_eq_true]
    exact ⟨constG_of_wf m c h.1, constGL_of_allWf m cs h.2⟩
end

section K3
variable {ren : BlockId → BlockId}

mutual
/-- A constant of leaves the renaming keeps is kept. -/
theorem renVal_fill (l : Leaves) (hp : renPPtr ren l.ptr = l.ptr) :
    ∀ t : Ty, renVal ren (Val.fill l t) = Val.fill l t
  | .void => by simp [Val.fill]
  | .int w => by simp [Val.fill]
  | .byte w => by
    simp only [Val.fill, renVal_byte]
    split <;> simp [map_renByte_ofRaw]
  | .fp f => by simp [Val.fill]
  | .ptr _ => by simp [Val.fill, hp]
  | .vec n t => by simp [Val.fill, renVal_fill l hp t]
  | .arr n t => by simp [Val.fill, renVal_fill l hp t]
  | .struct _ ts => by simp only [Val.fill, renVal_agg]; rw [renVal_fillList l hp ts]
theorem renVal_fillList (l : Leaves) (hp : renPPtr ren l.ptr = l.ptr) :
    ∀ ts : List Ty, (Val.fillList l ts).map (renVal ren) = Val.fillList l ts
  | [] => by simp [Val.fillList]
  | t :: ts => by
    simp only [Val.fillList, List.map_cons]
    rw [renVal_fill l hp t, renVal_fillList l hp ts]
end

end K3

/-- **The linked global table is the unlinked one renamed**, below `c.g`. -/
theorem StRen.global_get {c : Cut} {k : Off} {δ : Nat} {Z : List (BlockId × Nat)}
    {startFn : FnId} {sU sL : St} (h : StRen c k δ Z startFn sU sL)
    {g : Nat} (hg : g < c.g) :
    sL.addrs.globals[g]? = (sU.addrs.globals[g]?).map (renPtr c.ren) := by
  rw [← Array.getElem?_toList, ← List.getElem?_take_of_lt hg, h.globals, List.getElem?_map,
    Array.getElem?_toList]

section K3eval
variable [Who] {I : SInv} {c : Cut} {k : Off} {δ : Nat} {startFn : FnId} {oU oL : Orc}

mutual
/-- **An F4 constant evaluates to the renamed value** (globals below `c.g`). -/
theorem rr_constEval : ∀ cst : Const, Equiv.Corr.constL4 cst = true → constG c.g cst = true →
    RR I c k δ startFn oU oL (fun v v' => v' = renVal c.ren v) (cst.eval : M Val) cst.eval
  | .int w x, _, _ => by
    rw [Const.eval_int]; exact RR.pure (renVal_int _ _).symm
  | .null as, _, _ => by
    rw [Const.eval_null]
    exact RR.pure (by simp [renPPtr, renPtr_null c.ren_zero])
  | .poison t, _, _ => by
    rw [Const.eval_poison]; exact RR.pure (renVal_fill _ rfl t).symm
  | .undef t, _, _ => by
    rw [Const.eval_undef]; exact RR.pure (renVal_fill _ rfl t).symm
  | .zero t, _, _ => by
    rw [Const.eval_zero]
    exact RR.pure (renVal_fill _ (by simp [renPPtr, renPtr_null c.ren_zero]) t).symm
  | .global g as, _, hG => by
    simp only [constG, decide_eq_true_eq] at hG
    rw [Const.eval]
    refine RR.getAddrs_bind fun Z sU sL hs hI => ?_
    rw [hs.global_get hG]
    cases sU.addrs.globals[g]? with
    | none => exact RRAt.throw _ hs hI
    | some p => exact RRAt.pure (by simp [renPPtr]) hs hI
  | .vec t cs, h, hG => by
    simp only [Equiv.Corr.constL4, Bool.and_eq_true] at h
    simp only [constG] at hG
    rw [Const.eval]
    exact RR.bind (rr_constEvalList cs h.2 hG) fun vs vs' hv => RR.pure (by subst hv; simp)
  | .arr t cs, h, hG => by
    simp only [Equiv.Corr.constL4, Bool.and_eq_true] at h
    simp only [constG] at hG
    rw [Const.eval]
    exact RR.bind (rr_constEvalList cs h.2 hG) fun vs vs' hv => RR.pure (by subst hv; simp)
  | .struct p cs, h, hG => by
    cases p
    · simp only [Equiv.Corr.constL4] at h
      simp only [constG] at hG
      rw [Const.eval]
      exact RR.bind (rr_constEvalList cs h hG) fun vs vs' hv => RR.pure (by subst hv; simp)
    · simp [Equiv.Corr.constL4] at h
  | .func _, h, _ | .extern _, h, _ | .blockaddr _ _, h, _ => by simp [Equiv.Corr.constL4] at h
  | .bin .., h, _ | .cast .., h, _ | .gep .., h, _ => by simp [Equiv.Corr.constL4] at h
/-- `rr_constEval` of a list. -/
theorem rr_constEvalList : ∀ cs : List Const, Equiv.Corr.constL4L cs = true →
    constGL c.g cs = true →
    RR I c k δ startFn oU oL (fun vs vs' => vs' = vs.map (renVal c.ren))
      (Const.evalList cs : M (List Val)) (Const.evalList cs)
  | [], _, _ => by rw [Const.evalList]; exact RR.pure rfl
  | c0 :: cs, h, hG => by
    simp only [Equiv.Corr.constL4L, Bool.and_eq_true] at h
    simp only [constGL, Bool.and_eq_true] at hG
    rw [Const.evalList]
    exact RR.bind (rr_constEval c0 h.1 hG.1) fun v v' hv =>
      RR.bind (rr_constEvalList cs h.2 hG.2) fun vs vs' hvs =>
        RR.pure (by subst hv hvs; simp)
end

/-- **An F4 operand evaluates to the renamed value in the renamed environment.** -/
theorem rr_opdEval {ρU ρL : Env} (hρ : ρL = ρU.map (renVal c.ren)) :
    ∀ o : Opd, Equiv.Corr.opdL4 o = true → opdG c.g o = true →
      RR I c k δ startFn oU oL (fun v v' => v' = renVal c.ren v) (o.eval ρU : M Val) (o.eval ρL)
  | .loc lvl, _, _ => by
    subst hρ
    cases hv : ρU[lvl]? with
    | some v =>
      have hv' : (ρU.map (renVal c.ren))[lvl]? = some (renVal c.ren v) := by simp [hv]
      rw [Opd.eval_loc hv, Opd.eval_loc hv']
      exact RR.pure rfl
    | none =>
      have hv' : (ρU.map (renVal c.ren))[lvl]? = none := by simp [hv]
      simp only [Opd.eval, hv, hv']
      exact RR.throw _
  | .const cst, h, hG => by
    rw [Opd.eval_const, Opd.eval_const]
    exact rr_constEval cst h hG

/-- `rr_opdEval` of a list (`Opd.evalList`: `takeJump`'s and a call's arguments). -/
theorem rr_opdEvalList {ρU ρL : Env} (hρ : ρL = ρU.map (renVal c.ren)) :
    ∀ os : List Opd, (∀ o ∈ os, Equiv.Corr.opdL4 o = true ∧ opdG c.g o = true) →
      RR I c k δ startFn oU oL (fun vs vs' => vs' = vs.map (renVal c.ren))
        (Opd.evalList ρU os : M (List Val)) (Opd.evalList ρL os)
  | [], _ => by simp only [Opd.evalList, List.mapM_nil]; exact RR.pure rfl
  | o :: os, h => by
    have ho := h o (List.mem_cons_self ..)
    have hos := rr_opdEvalList hρ os fun o' ho' => h o' (List.mem_cons_of_mem _ ho')
    simp only [Opd.evalList, List.mapM_cons] at hos ⊢
    exact RR.bind (rr_opdEval hρ o ho.1 ho.2) fun v v' hv =>
      RR.bind hos fun vs vs' hvs => RR.pure (by subst hv hvs; simp)

end K3eval

end Equiv.Whole.StartLinkRel
