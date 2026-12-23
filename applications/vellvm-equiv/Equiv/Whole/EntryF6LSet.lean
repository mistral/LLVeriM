import Equiv.Whole.EntryF6Ptr
import Equiv.Ops.MemInvInitF4Quiet
import Equiv.Whole.BlockSane4Entry
import Equiv.Ops.MemInvInitF6L

/-!
# LLVM2Lean's set-up at F6: quiet, access-free, every block sane

Proofs of two statements of `EntryF6Ptr`, without `heval` (a pointer initialiser,
`Const.global`, reads the address table, so `Const.eval c = pure v` fails):

* `lQuiet6 : LQuiet6Stmt`: after `initModule`, and after `mainSetupL m f "todo"`, the state is
  `Quiet` and on the effect-check fast path (`accessFree`);
* `allSane6 : AllSane6Stmt`: after the same runs every block has a positive alignment and is not
  hidden (`BlockSane4Entry.AllSane`).

The one fact beyond F4 is `MemInvInitF6L.constEval_fixesSt`: the evaluation of a
constant `ConstRel` relates keeps the whole state (`Fixes id`). `ConstRel` has no `ptrtoint` (the
only constant that writes, through `castVal`'s `exposeR`) and no `inrange` `getelementptr` (which
sets `tagged`); its constants read the address table (`getAddrs`) or nothing. So every invariant
of the state is kept by the initialiser step (`kt_of_fixesId`), and the `KT` proofs of
`MemInvInitF4Quiet`/`MemInvInitF4Free`/`BlockSane4Entry` go through with that step in place of
`heval`'s `rw [hv, pure_bind]`.

Also exposed for `MemF6InitF6Ptr` (A): `initModule_accessFree6` and `mainSetupL_accessFree6`.
-/

namespace Equiv.Whole.EntryF6LSet

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.CallKept
open Equiv.Corr (ZeroConst ConstRel ConstsRel VExp CorrP lower)
open Equiv.Fragment (InF6)
open Equiv.Ops.MemInvInitF4 (Quiet KT.forIn_prefix kt_allocCode GChain FChain)
open Equiv.Whole.BlockSane4Entry (AllSane allSane_empty blockAlign_pos_corr)

/-! ## A related constant's evaluation keeps the state

The fact itself is `MemInvInitF6L.constEval_fixesSt` (a base lemma). Here it is
only turned into a `KT` step. -/

section
variable {w : Who}

/-- A state-keeping evaluation keeps every invariant. -/
theorem kt_of_fixesId {α : Type} {x : M α} (hx : Fixes (id : St → St) x) (J : St → Prop) :
    KT J x (fun _ => J) :=
  KT.of_run fun o s hs => by
    split
    · rename_i e; have := hx.run e; simp only [id] at this; exact this ▸ hs
    · trivial
    · trivial
end

/-- **Every initialiser of a related module keeps the state** (`CorrWith.globals`' `GlobalRel`). -/
theorem initFixesId_of_corr {p : Equiv.Fragment.Prog} {m : Module} (hc : CorrP p m) :
    ∀ g ∈ m.globals.toList, ∀ c, g.init = some c →
      (letI : Who := Who.main; Fixes (id : St → St) (Const.eval c : M Val)) := by
  intro g hg c hgc
  obtain ⟨ws, hw⟩ := hc.1
  obtain ⟨q, -, hq⟩ := Equiv.Whole.BlockSane4Entry.forall2_mem_right hw.globals hg
  obtain ⟨e, c', -, hc', hr⟩ := hq.2.2.2.2.2.1
  rw [hgc] at hc'
  cases hc'
  exact Equiv.Ops.MemInvInitF6L.constEval_fixesSt hr

/-! ## `initModule` keeps any invariant its other steps keep -/

section
variable [Who]

/-- **`initModule` keeps an invariant `J`** that tick bumps, the address table, and each memory
step (a global's allocation, a code block's, an initialiser's write) keep, when every initialiser's
evaluation keeps the state. -/
theorem initModule_keeps' {m : Module} (J : St → Prop)
    (hfix : ∀ g ∈ m.globals.toList, ∀ c, g.init = some c → Fixes (id : St → St) (Const.eval c : M Val))
    (hb : ∀ s k, J s → J (HasTicks.bump s k))
    (ha : ∀ s A, J s → J (s.setAddrs A))
    (hg : ∀ g ∈ m.globals.toList, ∀ s c p mm, J s → s.mem.allocGlobal g.ty.allocSize g.blockAlign
      g.isConst c (g.isConst && g.unnamedAddr) g.space .all = .ok (p, mm) → J (s.setMem mm))
    (hf : ∀ s c u l p mm, J s → s.mem.allocFunc c u l = .ok (p, mm) → J (s.setMem mm))
    (hi : ∀ s b t v mm, J s → s.mem.initGlobal b t v = .ok mm → J (s.setMem mm)) :
    KT J (IR.initModule m : M Unit) (fun _ => J) := by
  unfold IR.initModule
  dsimp only
  rw [← Array.forIn_toList]
  simp only [access_mem, memAccess]
  split
  · exact KT.unsupported _
  have kc : KT J (chooseInt : M Nat) (fun _ => J) :=
    Equiv.Ops.MemInvInitF4.KT.chooseInt'.conseq (fun _ h => h) fun _ _ ⟨s₀, h₀, e⟩ => e ▸ hb s₀ _ h₀
  refine KT.bind (R := fun _ => J) ?_ fun gs => ?_
  · refine KT.forIn_list (fun _ => J) fun x hx b => ?_
    exact kc.bind fun c => (KT.liftMem fun s hs p mm e => hg x hx s c p mm hs e).bind fun p =>
      KT.pure _ fun _ h => h
  refine (kt_allocCode J hb hf _ _).bind fun funcs => ?_
  refine (kt_allocCode J hb hf _ _).bind fun decls => ?_
  refine KT.bind (R := fun _ => J) ?_ fun bl => ?_
  · refine KT.forIn_list (fun _ => J) fun x _ b => ?_
    refine (KT.forIn_list (fun _ => J) fun l _ b' => ?_).bind fun r => KT.pure _ fun s h => h
    exact kc.bind fun c => (KT.liftMem fun s hs p mm e => hf s c _ _ p mm hs e).bind fun p =>
      KT.pure _ fun _ h => h
  refine (KT.modify (Q := fun _ => J) fun s h => ha s _ h).bind fun _ => ?_
  refine (KT.forIn_prefix (fun x => x.1 ∈ m.globals.toList) (fun _ _ => J)
    (fun pre x _ hx => ?_) (m.globals.toList.zip gs.toList) [] PUnit.unit
    (fun x hx => (List.of_mem_zip hx).1)).bind fun _ => KT.pure () fun _ h => h
  obtain ⟨g, p⟩ := x
  dsimp only at hx ⊢
  split
  · rename_i c hc
    refine (kt_of_fixesId (hfix g hx c hc) J).bind fun v => ?_
    exact (KT.memWrite fun s hs _ e => hi s _ _ _ _ hs e).bind fun _ => KT.pure _ fun _ h => ⟨_, rfl, h⟩
  · -- `init = none`: the environment's bytes (`chooseEnvs`, then an `initGlobal` of `Val.ofEnv`;
    -- LLVM2Lean `IR/Sem/Run.lean`).
    refine (Equiv.Ops.MemInvInitF4.KT.chooseEnvs' (fun s h => hb s _ h) _).bind fun ks => ?_
    exact (KT.memWrite fun s hs _ e => hi s _ _ _ _ hs e).bind fun _ => KT.pure _ fun _ h => ⟨_, rfl, h⟩

/-- `initModule_keeps'` for an invariant every memory update keeps. -/
theorem initModule_keeps {m : Module} (J : St → Prop)
    (hfix : ∀ g ∈ m.globals.toList, ∀ c, g.init = some c → Fixes (id : St → St) (Const.eval c : M Val))
    (hb : ∀ s k, J s → J (HasTicks.bump s k))
    (hm : ∀ s mm, J s → J (s.setMem mm))
    (ha : ∀ s A, J s → J (s.setAddrs A)) :
    KT J (IR.initModule m : M Unit) (fun _ => J) :=
  initModule_keeps' J hfix hb ha (fun _ _ s _ _ _ h _ => hm s _ h) (fun s _ _ _ _ _ h _ => hm s _ h)
    (fun s _ _ _ _ h _ => hm s _ h)

end

/-! ## Quiet and access-free -/

/-- `{ mem := Mem.empty }` is `St.init`. -/
theorem init_eq : ({ mem := Mem.empty } : St) = St.init := rfl

theorem initModule_quiet6 {p : Equiv.Fragment.Prog} {m : Module} (hc : CorrP p m) {o : Orc} {s1 : St}
    {l : List Event}
    (hrun : (haveI : Who := Who.main; (initModule m : M Unit).run o { mem := Mem.empty } =
      .ret l (.ok (), s1))) : Quiet s1 := by
  letI : Who := Who.main
  have := (initModule_keeps Quiet (initFixesId_of_corr hc)
    (fun s k h => by simpa [Quiet, HasTicks.bump, HasTicks.setTicks] using h)
    (fun s _ h => by simpa [Quiet] using h) (fun s _ h => by simpa [Quiet, StG.setAddrs] using h)).run
    (o := o) (s := { mem := Mem.empty }) Equiv.Ops.MemInvInitF4.init_quiet
  rw [hrun] at this
  exact this

/-- **`initModule`'s end state is on the fast path at F6** (A). -/
theorem initModule_accessFree6 {p : Equiv.Fragment.Prog} {m : Module} (_hp : InF6 p)
    (hc : CorrP p m) {o : Orc} {s1 : St}
    (hrun : (haveI : Who := Who.main; (initModule m : M Unit).run o { mem := Mem.empty } =
      .ret [] (.ok (), s1))) : s1.accessFree = true := by
  letI : Who := Who.main
  -- `initModule` sets the `errno` address (LLVM2Lean `IR/Sem/Run.lean`), which
  -- `accessFree` reads through each activation (`IR/Sem/State.lean`): there is none yet.
  have := (initModule_keeps (fun s => s.accessFree = true ∧ s.acts = []) (initFixesId_of_corr hc)
    (fun s k h => by simpa [HasTicks.bump, HasTicks.setTicks] using h)
    (fun s _ h => by simpa using h)
    (fun s _ h => by
      obtain ⟨h1, h2⟩ := h
      simp only [StG.accessFree, Bool.and_eq_true] at h1
      simpa [h2, StG.setAddrs, StG.accessFree] using h1)).run
    (o := o) (s := { mem := Mem.empty }) ⟨Equiv.Ops.MemInvInitF4.init_accessFree, rfl⟩
  rw [hrun] at this
  exact this.1

theorem mainSetupL_keeps {m : Module} {f : FnId} (J : St → Prop)
    (hfix : ∀ g ∈ m.globals.toList, ∀ c, g.init = some c →
      (letI : Who := Who.main; Fixes (id : St → St) (Const.eval c : M Val)))
    (hb : ∀ s k, J s → J (HasTicks.bump s k))
    (hm : ∀ s mm, J s → J (s.setMem mm))
    (ha : ∀ s A, J s → J (s.setAddrs A)) :
    KT J (Equiv.Sim.L.mainSetupL m f "todo" : M CallTarget) (fun _ => J) := by
  letI : Who := Who.main
  have kc : KT J (chooseInt : M Nat) (fun _ => J) :=
    Equiv.Ops.MemInvInitF4.KT.chooseInt'.conseq (fun _ h => h) fun _ _ ⟨s₀, h₀, e⟩ => e ▸ hb s₀ _ h₀
  have kl : ∀ {α : Type} {f : Mem → Except Outcome (α × Mem)}, KT J (IR.liftMem f) (fun _ => J) :=
    KT.liftMem fun s hs _ _ _ => hm s _ hs
  have kw : ∀ {f : Mem → Except Outcome Mem}, KT J (IR.memWrite f) (fun _ => J) :=
    KT.memWrite fun s hs _ _ => hm s _ hs
  unfold Equiv.Sim.L.mainSetupL
  refine (initModule_keeps J hfix hb hm ha).bind fun _ => ?_
  rw [bind_assoc]
  refine KT.bind (R := fun _ => J) ?_ fun _ => by rw [pure_bind]; exact KT.pure _ fun _ h => h
  unfold Equiv.Sim.L.argvSetupL
  exact kc.bind fun _ => kl.bind fun _ => kw.bind fun _ => kc.bind fun _ => kl.bind fun _ =>
    kw.bind fun _ => KT.pure _ fun _ h => h

/-- **`mainSetupL`'s end state is on the fast path at F6** (A). -/
theorem mainSetupL_accessFree6 {p : Equiv.Fragment.Prog} {m : Module} (_hp : InF6 p)
    (hc : CorrP p m) {f : FnId} {o : Orc} {ct : CallTarget} {s1 : St}
    (hrun : (Equiv.Sim.L.mainSetupL m f "todo" : M CallTarget).run o St.init = .ret [] (.ok ct, s1)) :
    s1.accessFree = true := by
  -- `initModule` sets the `errno` address (LLVM2Lean `IR/Sem/Run.lean`), which
  -- `accessFree` reads through each activation (`IR/Sem/State.lean`): there is none yet.
  have := (mainSetupL_keeps (f := f) (fun s => s.accessFree = true ∧ s.acts = []) (initFixesId_of_corr hc)
    (fun s k h => by simpa [HasTicks.bump, HasTicks.setTicks] using h)
    (fun s _ h => by simpa using h)
    (fun s _ h => by
      obtain ⟨h1, h2⟩ := h
      simp only [StG.accessFree, Bool.and_eq_true] at h1
      simpa [h2, StG.setAddrs, StG.accessFree] using h1)).run
    (o := o) (s := St.init) ⟨Equiv.Ops.MemInvInitF4.init_accessFree, rfl⟩
  rw [hrun] at this
  exact this.1

theorem mainSetupL_quiet6 {p : Equiv.Fragment.Prog} {m : Module} (hc : CorrP p m) {f : FnId} {o : Orc}
    {ct : CallTarget} {s1 : St}
    (hrun : (Equiv.Sim.L.mainSetupL m f "todo" : M CallTarget).run o St.init = .ret [] (.ok ct, s1)) :
    Quiet s1 := by
  have := (mainSetupL_keeps (f := f) Quiet (initFixesId_of_corr hc)
    (fun s k h => by simpa [Quiet, HasTicks.bump, HasTicks.setTicks] using h)
    (fun s _ h => by simpa [Quiet] using h) (fun s _ h => by simpa [Quiet, StG.setAddrs] using h)).run
    (o := o) (s := St.init) Equiv.Ops.MemInvInitF4.init_quiet
  rw [hrun] at this
  exact this

/-- **(b) `LQuiet6Stmt`**: LLVM2Lean's set-up is quiet and access-free at F6, without `heval`. -/
theorem lQuiet6 : Equiv.Whole.EntryF6Ptr.LQuiet6Stmt := fun _ _ hp hc =>
  ⟨fun _ _ hrun => ⟨initModule_quiet6 hc hrun, initModule_accessFree6 hp hc hrun⟩,
   fun _ _ _ _ hrun => ⟨mainSetupL_quiet6 hc hrun, mainSetupL_accessFree6 hp hc hrun⟩⟩

/-! ## Every block sane -/

/-- `AllSane` of the state's memory. -/
abbrev AS (s : St) : Prop := AllSane s.mem

theorem initModule_allSane_kt {p : Equiv.Fragment.Prog} {m : Module} (hc : CorrP p m) :
    KT AS (haveI : Who := Who.main; (IR.initModule m : M Unit)) (fun _ => AS) := by
  letI : Who := Who.main
  have hal := blockAlign_pos_corr hc.1
  exact initModule_keeps' AS (initFixesId_of_corr hc) (fun _ _ h => h) (fun _ _ h => h)
    (fun g hg _ _ _ _ h e => AllSane.allocGlobal h (hal g hg) e)
    (fun _ _ _ _ _ _ h e => AllSane.allocFunc h e)
    (fun _ _ _ _ _ h e => fun b k hk => h b k (by
      have hb := Equiv.Ops.MemInvInitF4.initGlobal_blocks e
      simp only [Mem.meta?, StG.setMem, hb] at hk ⊢; exact hk))

theorem initModule_allSane6 {p : Equiv.Fragment.Prog} {m : Module} (hc : CorrP p m) {o : Orc}
    {s1 : St} {l : List Event}
    (hrun : (haveI : Who := Who.main; (initModule m : M Unit).run o { mem := Mem.empty } =
      .ret l (.ok (), s1))) : AllSane s1.mem := by
  have := (initModule_allSane_kt hc).run (o := o) (s := { mem := Mem.empty }) allSane_empty
  rw [hrun] at this
  exact this

theorem mainSetupL_allSane6 {p : Equiv.Fragment.Prog} {m : Module} (hc : CorrP p m) {f : FnId}
    {o : Orc} {ct : CallTarget} {s1 : St}
    (hrun : (Equiv.Sim.L.mainSetupL m f "todo" : M CallTarget).run o St.init = .ret [] (.ok ct, s1)) :
    AllSane s1.mem := by
  letI : Who := Who.main
  have kc : KT AS (chooseInt : M Nat) (fun _ => AS) :=
    Equiv.Ops.MemInvInitF4.KT.chooseInt'.conseq (fun _ h => h) fun _ _ ⟨s₀, h₀, e⟩ => e ▸ h₀
  have kg : ∀ {n : Nat} {c : Nat}, KT AS (IR.liftMem (·.allocGlobal n 8 false c) : M Ptr) (fun _ => AS) :=
    KT.liftMem fun s hs _ _ e => AllSane.allocGlobal hs (by decide) e
  have kw : ∀ {f : Mem → Mem}, (∀ mm, AllSane mm → AllSane (f mm)) →
      KT AS (IR.memWrite fun mm => .ok (f mm)) (fun _ => AS) :=
    fun hf => KT.memWrite fun s hs _ e => by cases e; exact hf _ hs
  have hk : KT AS (Equiv.Sim.L.mainSetupL m f "todo" : M CallTarget) (fun _ => AS) := by
    unfold Equiv.Sim.L.mainSetupL
    refine (initModule_allSane_kt hc).bind fun _ => ?_
    rw [bind_assoc]
    refine KT.bind (R := fun _ => AS) ?_ fun _ => by rw [pure_bind]; exact KT.pure _ fun _ h => h
    unfold Equiv.Sim.L.argvSetupL
    exact kc.bind fun _ => kg.bind fun _ => (kw fun _ h => h.writeBytes _ _ _).bind fun _ =>
      kc.bind fun _ => kg.bind fun _ => (kw fun _ h => h.writeBytes _ _ _).bind fun _ =>
        KT.pure _ fun _ h => h
  have := hk.run (o := o) (s := St.init) allSane_empty
  rw [hrun] at this
  exact this

/-- **(b) `AllSane6Stmt`**: after LLVM2Lean's set-up at F6 every block is sane, without `heval`. -/
theorem allSane6 : Equiv.Whole.EntryF6Ptr.AllSane6Stmt := fun _ _ _ hc =>
  ⟨fun _ _ hrun => initModule_allSane6 hc hrun, fun _ _ _ _ hrun => mainSetupL_allSane6 hc hrun⟩

end Equiv.Whole.EntryF6LSet
