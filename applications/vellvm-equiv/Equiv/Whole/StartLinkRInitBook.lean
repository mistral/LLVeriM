import Equiv.Whole.StartLinkInit
import Equiv.Whole.StartLinkPrologue
import Equiv.Whole.EntryF6LSet
import Equiv.Whole.StartLinkRen

/-!
# R-init under the address-free renaming: the bookkeeping fields at the init pair

Under the address-free `MemRen`, `rel_init` is assembled
from `StRen`'s fields at the init pair. `sU` is the unlinked state after `mainSetupG m f args`.
`sL` is the linked state at `main`'s call: `StartLinkPrologue.prologueStA` (shape A) or
`prologueStB` (shape B), after `mainSetupG lm (Start.startFn lm) (pure [])`. This file proves the
fields that do not involve `MemRen` or `OrcRel`. They are stated directly on `sU`/`sL`, not
through `StRen`.

**Group (a): the default fields.** The fields are `active`, `acts`, `mark_ge`, `eh`, `atexit`,
`nextAct`, `tagged`, `envHeld`, `envKept`, `deferWhy`, `spawned` and `os`.
* `Bare s`: every field of `s` other than `mem`, `ticks` and `addrs` has its default (`St.init`'s).
  `St.init` is `Bare`, and tick bumps, memory updates and address-table updates keep it.
* `bare_unlinked`: `mainSetupG m f args` (`initModule m`, then `mainArgsL`'s set-up, which only
  draws, allocates globals and writes bytes) ends `Bare`. `EntryF6LSet.initModule_keeps`, whose
  initialisers keep the state by `initFixesId_of_corr`.
* `bare_linked`: the same for `mainSetupG lm (Start.startFn lm) (pure [])`. `lm`'s initialisers
  are `m`'s, plus the `errno` object's `pure` (`StartLinkInit.linkGlobals_F4`, `errno_init`).
* `bookA`: for `Bare sU` and `Bare s1`, the entered state `enteredSt lm a s1`, with any counters
  and memory (so both `prologueStA` and `prologueStB`, `bookA_shapeA` / `bookA_shapeB`), has
  `StRen`'s default fields against `sU` under every renaming. `sU.acts = []`, so `mark_ge` holds
  vacuously and `acts` holds for every map of the activations.
-/

open LLVM2Lean LLVM2Lean.IR FVM LLVM2Lean.IR.CallKept
open Equiv.Whole.StartLinkRen (renPtr renVal)

namespace Equiv.Whole.StartLinkRInitBook
set_option autoImplicit false

/-! ## `Bare` states -/

/-- **A bare state**: every field other than the memory, the counters and the address table has
its initial value. -/
def Bare (s : St) : Prop := s = { mem := s.mem, ticks := s.ticks, addrs := s.addrs }

theorem bare_init : Bare St.init := rfl

theorem Bare.bump {s : St} (h : Bare s) (k : ChoiceKind) : Bare (HasTicks.bump s k) := by
  unfold Bare at *
  rw [h]; rfl

theorem Bare.setMem {s : St} (h : Bare s) (mm : Mem) : Bare (s.setMem mm) := by
  unfold Bare at *
  rw [h]; rfl

theorem Bare.setAddrs {s : St} (h : Bare s) (A : Addrs) : Bare (s.setAddrs A) := by
  unfold Bare at *
  rw [h]; rfl

/-! ## The set-ups end bare -/

section
variable [Who]

/-- `mainArgsL`'s set-up keeps an invariant that internal tick bumps and memory updates keep
(it draws no environment answer). -/
theorem kt_mainArgsL_keeps {file : String} {fn : Func} {args : M (List Val)} (J : St → Prop)
    (hb : ∀ s, J s → J (HasTicks.bump s .int)) (hm : ∀ s mm, J s → J (s.setMem mm))
    (h : Equiv.Whole.mainArgsL file fn = .ok args) : KT J args (fun _ => J) := by
  have kc : KT J (chooseInt : M Nat) (fun _ => J) :=
    Equiv.Ops.MemInvInitF4.KT.chooseInt'.conseq (fun _ h => h) fun _ _ ⟨s₀, h₀, e⟩ => e ▸ hb s₀ h₀
  have kl : ∀ {α : Type} {f : Mem → Except Outcome (α × Mem)}, KT J (IR.liftMem f) (fun _ => J) :=
    KT.liftMem fun s hs _ _ _ => hm s _ hs
  have kw : ∀ {f : Mem → Except Outcome Mem}, KT J (IR.memWrite f) (fun _ => J) :=
    KT.memWrite fun s hs _ _ => hm s _ hs
  unfold Equiv.Whole.mainArgsL at h
  split at h
  · cases h
    refine KT.bind (R := fun _ => J) ?_ fun _ => KT.pure _ fun _ h => h
    unfold Equiv.Sim.L.argvSetupL
    exact kc.bind fun _ => kl.bind fun _ => kw.bind fun _ => kc.bind fun _ => kl.bind fun _ =>
      kw.bind fun _ => KT.pure _ fun _ h => h
  · revert h
    generalize (List.mapM (m := Except String) _ fn.ty.params : Except String (List Val)) = r
    cases r with
    | error _ => intro h; cases h
    | ok vs => intro h; cases h; exact KT.pure _ fun _ h => h

end

/-- **The unlinked set-up ends bare.** -/
theorem bare_unlinked {p : Equiv.Fragment.Prog} {m : Module} {file : String} {f : FnId}
    {args : M (List Val)} {o : Orc} {l : List Event} {c : CallTarget} {sU : St}
    (hc : Equiv.Corr.CorrP p m) (hst : Equiv.Whole.startL m file = some (f, args))
    (hrun : (Equiv.Whole.mainSetupG m f args).run o St.init = .ret l (.ok c, sU)) : Bare sU := by
  letI : Who := Who.main
  obtain ⟨fn, ha⟩ : ∃ fn, Equiv.Whole.mainArgsL file fn = .ok args := by
    unfold Equiv.Whole.startL at hst
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hst
    obtain ⟨f₀, -, fn, -, h⟩ := hst
    revert h
    split
    · rename_i a ha; intro h; cases h; exact ⟨fn, ha⟩
    · intro h; cases h
  have hk : KT Bare (Equiv.Whole.mainSetupG m f args) (fun _ => Bare) := by
    unfold Equiv.Whole.mainSetupG
    refine (Equiv.Whole.EntryF6LSet.initModule_keeps Bare
      (Equiv.Whole.EntryF6LSet.initFixesId_of_corr hc) (fun s k h => h.bump k)
      (fun s mm h => h.setMem mm) (fun s A h => h.setAddrs A)).bind fun _ => ?_
    refine KT.bind (R := fun _ => Bare) ?_ fun _ => KT.pure _ fun _ h => h
    exact kt_mainArgsL_keeps Bare (fun s h => h.bump _) (fun s mm h => h.setMem mm) ha
  have := hk.run (o := o) bare_init
  rw [hrun] at this
  exact this

/-- **Every initialiser of the start link of an F4 module keeps the state**: `m`'s
(`initFixesId_of_corr`) and the `errno` object's (`pure`, `StartLinkInit.errno_init`). -/
theorem linkFixesId {p : Equiv.Fragment.Prog} {m lm : Module} (hp : Equiv.Fragment.InF4 p)
    (hc : Equiv.Corr.CorrP p m) (hl : Start.link m = .ok lm) :
    ∀ g ∈ lm.globals.toList, ∀ c, g.init = some c →
      (letI : Who := Who.main; Fixes (id : St → St) (Const.eval c : M Val)) := by
  letI : Who := Who.main
  obtain ⟨main, start, rfl⟩ := Equiv.Whole.StartLinkInit.link_eq hl
  have hM := Equiv.Ops.MemInvInitF4.modF4_of_inF4 hp hc
  have hdb : Equiv.Corr.DeclsBuiltin m := Equiv.Corr.declsBuiltin_of_corr5 hc.1
    (Equiv.Whole.WalkLibLocalsF6.declOkD_of_inF6 hp.inF5.inF6)
  have hsome : ∀ g ∈ m.globals.toList, g.init.isSome = true := by
    intro gl hgl
    obtain ⟨g, -, hr⟩ := Equiv.Corr.forall2_mem_right hM.globals gl hgl
    obtain ⟨-, -, -, -, -, ⟨e, c, -, hci, -⟩, -⟩ := hr
    simp [hci]
  have hg : (Start.linkWith m main start false).globals =
      m.globals ++ (if Start.needsErrno m then #[Start.errnoGlobal] else #[]) :=
    Equiv.Whole.StartLinkInit.linkGlobals_F4 hdb hsome
  intro g hgm c hgc
  have hmem : g ∈ m.globals.toList ∨ g = Start.errnoGlobal := by
    rw [hg] at hgm
    split at hgm <;> simp_all
  rcases hmem with h | rfl
  · exact Equiv.Whole.EntryF6LSet.initFixesId_of_corr hc g h c hgc
  · obtain ⟨v, hv, -⟩ := Equiv.Whole.StartLinkInit.errno_init c hgc
    rw [hv]
    exact Fixes.pure' _

/-- **The linked set-up ends bare.** -/
theorem bare_linked {p : Equiv.Fragment.Prog} {m lm : Module} {o : Orc} {l : List Event}
    {c : CallTarget} {s1 : St} (hp : Equiv.Fragment.InF4 p) (hc : Equiv.Corr.CorrP p m)
    (hl : Start.link m = .ok lm)
    (hrun : (Equiv.Whole.mainSetupG lm (Start.startFn lm) (pure [])).run o St.init =
      .ret l (.ok c, s1)) : Bare s1 := by
  letI : Who := Who.main
  have hk : KT Bare (Equiv.Whole.mainSetupG lm (Start.startFn lm) (pure []))
      (fun _ => Bare) := by
    unfold Equiv.Whole.mainSetupG
    refine (Equiv.Whole.EntryF6LSet.initModule_keeps Bare (linkFixesId hp hc hl)
      (fun s k h => h.bump k) (fun s mm h => h.setMem mm) (fun s A h => h.setAddrs A)).bind
      fun _ => ?_
    refine KT.bind (R := fun _ => Bare) (KT.pure _ fun _ h => h) fun _ => KT.pure _ fun _ h => h
  have := hk.run (o := o) bare_init
  rw [hrun] at this
  exact this

/-! ## The default fields at the init pair -/

/-- **`StRen`'s default fields at the init pair**, under every renaming (`ren` for blocks, `g` for
activations, `F` for exit handlers). `mark_ge` is vacuous since `sU.acts = []`. -/
structure BookA (startFn : FnId) (sU sL : St) : Prop where
  activeU : sU.active = []
  actsU : sU.acts = []
  active : sL.active = sU.active ++ [startFn]
  acts : ∀ g : Act → Act, ∃ sa, sL.acts = sU.acts.map g ++ [sa]
  mark_ge : ∀ P : Act → Prop, ∀ a ∈ sU.acts, P a
  eh : ∀ ren : BlockId → BlockId, sL.eh = sU.eh.map (renPtr ren)
  atexit : ∀ F : Val × Val → Val × Val,
    sL.atexit = { sU.atexit with handlers := sU.atexit.handlers.map F }
  nextAct : sL.nextAct = sU.nextAct
  tagged : sL.tagged = sU.tagged
  envHeld : ∀ ren : BlockId → BlockId, sL.envHeld = sU.envHeld.map fun h => (ren h.1, h.2)
  envKept : ∀ ren : BlockId → BlockId, sL.envKept = sU.envKept.map fun h => (ren h.1, h.2)
  deferWhy : sL.deferWhy = sU.deferWhy
  spawned : sL.spawned = sU.spawned
  os : sL.os = sU.os

/-- **The entered linked state against a bare unlinked one**: the start frame's activation is the
only one, every other default field is the initial one on both sides. Any counters `t` and memory
`mem` (shape B's `prologueStB` changes both). -/
theorem bookA {lm : Module} {a : FnAttrs} {sU s1 : St} (hU : Bare sU) (h1 : Bare s1)
    (t : Ticks) (mem : Mem) :
    BookA (Start.startFn lm) sU { Equiv.Whole.StartLinkPrologue.enteredSt lm a s1 with
      ticks := t, mem := mem } := by
  unfold Bare at hU h1
  rw [hU, h1]
  refine ⟨rfl, rfl, rfl, fun _ => ⟨_, rfl⟩, fun _ _ h => by simp at h, fun _ => rfl,
    fun _ => rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, rfl, rfl, rfl⟩

/-- `bookA` at shape A's prologue end (`prologueStA`). -/
theorem bookA_shapeA {lm : Module} {f : FnId} {main : Func} {sU s1 : St} (hU : Bare sU)
    (h1 : Bare s1) :
    BookA (Start.startFn lm) sU (Equiv.Whole.StartLinkPrologue.prologueStA lm f main s1) :=
  bookA (a := (Equiv.Whole.StartLinkWf.startA f main).attrs) hU h1
    (Equiv.Whole.StartLinkPrologue.prologueStA lm f main s1).ticks
    (Equiv.Whole.StartLinkPrologue.prologueStA lm f main s1).mem

/-- `bookA` at shape B's prologue end (`prologueStB`). -/
theorem bookA_shapeB {lm : Module} {n : Nat} {f : FnId} {main : Func} {sU s1 : St}
    {file : String} {str arr : Ptr} {m2 : Mem} (hU : Bare sU) (h1 : Bare s1) :
    BookA (Start.startFn lm) sU
      (Equiv.Whole.StartLinkPrologue.prologueStB lm n f main s1 file str arr m2) :=
  bookA (a := (Equiv.Whole.StartLinkWf.startB n f main).attrs) hU h1 _ _

end Equiv.Whole.StartLinkRInitBook
