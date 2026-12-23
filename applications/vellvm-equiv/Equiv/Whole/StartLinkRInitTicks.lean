import Equiv.Whole.StartLinkRInitBook
import Equiv.Whole.F6OracleTick
import Equiv.Whole.StartLinkRelOrc
import Equiv.Whole.ArgvStrErrnoReach
import Equiv.Whole.StartLinkExtraReach
import Equiv.Whole.StartLinkStartOps

/-!
# R-init under (4), group (b): counters, `errno`, `allOptnone` at the init pair

`StRen`'s fields `tickI`, `tickE`, `errnoU`, `errnoL`, `optL` at the init pair
(`sU` after `mainSetupG m f args`, `sL` = `prologueStA`/`prologueStB` after the linked set-up).

* `kt_initModule_addrs`: `initModule m` ends with the address table it sets (`errno :=
  Start.errnoAddr m globals`, `allOptnone := m.allOptnone`); the initialisers keep it.
* `kt_initModule_env`: when every global has an initialiser, `initModule` draws no environment
  answer (`chooseEnvs` only runs for a global without one, LLVM2Lean `IR/Sem/Run.lean`).
-/

open LLVM2Lean LLVM2Lean.IR FVM LLVM2Lean.IR.CallKept
open Equiv.Whole.StartLinkRel
open Equiv.Whole.StartLink (startDraws startOf withStart)

namespace Equiv.Whole.StartLinkRInitBook
set_option autoImplicit false

section
variable [Who]

/-- **`initModule`'s address table**: the one it sets, kept by the initialisers. -/
theorem kt_initModule_addrs (m : Module) :
    KT (fun _ => True) (IR.initModule m : M Unit) (fun _ s =>
      s.addrs.errno = Start.errnoAddr m s.addrs.globals ∧ s.addrs.allOptnone = m.allOptnone) := by
  unfold IR.initModule
  dsimp only
  rw [← Array.forIn_toList]
  simp only [access_mem, memAccess]
  split
  · exact KT.unsupported _
  refine (UBFreeOracleIndepB.kt_true _).bind fun gs => ?_
  refine (UBFreeOracleIndepB.kt_true _).bind fun funcs => ?_
  refine (UBFreeOracleIndepB.kt_true _).bind fun decls => ?_
  refine (UBFreeOracleIndepB.kt_true _).bind fun bl => ?_
  refine (KT.modify (Q := fun _ s => s.addrs.errno = Start.errnoAddr m s.addrs.globals ∧
    s.addrs.allOptnone = m.allOptnone) fun s _ => ⟨rfl, rfl⟩).bind fun _ => ?_
  refine KT.bind (ArgvStrEq.Keep.kt_akeeps ?_ (fun a => a.errno = Start.errnoAddr m a.globals ∧
    a.allOptnone = m.allOptnone)) fun _ => KT.pure () fun _ h => h
  refine Fixes.forIn_list fun x _ => ?_
  obtain ⟨g, p⟩ := x
  dsimp only
  open Equiv.Ops.AddrsKeep in
  split <;> keeps <;> exact akeeps_constEval _

/-- `allocCode` keeps an invariant that internal tick bumps and `allocFunc` steps keep. -/
theorem kt_allocCode_int (J : St → Prop) (hb : ∀ s, J s → J (HasTicks.bump s .int))
    (ha : ∀ s c u l p mm, J s → s.mem.allocFunc c u l = .ok (p, mm) → J (s.setMem mm))
    (n : Nat) (u : Nat → Bool) : KT J (IR.allocCode n u : M _) (fun _ => J) := by
  unfold IR.allocCode
  dsimp only
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [access_mem, memAccess]
  refine (KT.forIn_list (fun _ => J) fun x _ b => ?_).bind fun ps => KT.pure ps fun _ h => h
  refine Equiv.Ops.MemInvInitF4.KT.chooseInt'.bind fun c => ?_
  refine (KT.liftMem (Q := fun _ => J) fun s hs a mm e => ?_).bind fun p => KT.pure _ fun _ h => h
  obtain ⟨s₀, h₀, rfl⟩ := hs
  exact ha _ _ _ _ _ _ (hb _ h₀) e

/-- **`initModule` draws no environment answer** when every global has an initialiser whose
evaluation keeps the state (`chooseEnvs` runs only for a global without one, LLVM2Lean
`IR/Sem/Run.lean`). -/
theorem kt_initModule_env {m : Module}
    (hfix : ∀ g ∈ m.globals.toList, ∀ c, g.init = some c → Fixes (id : St → St) (Const.eval c : M Val))
    (hsome : ∀ g ∈ m.globals.toList, g.init.isSome = true) (k : Nat) :
    KT (fun s => s.ticks.env = k) (IR.initModule m : M Unit) (fun _ s => s.ticks.env = k) := by
  let J : St → Prop := fun s => s.ticks.env = k
  have hb : ∀ s, J s → J (HasTicks.bump s .int) := fun s h => by
    show (HasTicks.ticks (HasTicks.bump s .int)).env = k
    rw [HasTicks.ticks_bump]; exact h
  have hm : ∀ s mm, J s → J (s.setMem mm) := fun s mm h => by
    show (s.setMem mm).ticks.env = k; rw [St.ticks_setMem]; exact h
  have hf : ∀ s c u l p mm, J s → s.mem.allocFunc c u l = .ok (p, mm) → J (s.setMem mm) :=
    fun s _ _ _ _ mm h _ => hm s mm h
  have kc : KT J (chooseInt : M Nat) (fun _ => J) :=
    Equiv.Ops.MemInvInitF4.KT.chooseInt'.conseq (fun _ h => h) fun _ _ ⟨s₀, h₀, e⟩ => e ▸ hb s₀ h₀
  unfold IR.initModule
  dsimp only
  rw [← Array.forIn_toList]
  simp only [access_mem, memAccess]
  split
  · exact KT.unsupported _
  refine KT.bind (R := fun _ => J) ?_ fun gs => ?_
  · refine KT.forIn_list (fun _ => J) fun x hx b => ?_
    exact kc.bind fun c => (KT.liftMem fun s hs p mm e => hm s mm hs).bind fun p =>
      KT.pure _ fun _ h => h
  refine (kt_allocCode_int J hb hf _ _).bind fun funcs => ?_
  refine (kt_allocCode_int J hb hf _ _).bind fun decls => ?_
  refine KT.bind (R := fun _ => J) ?_ fun bl => ?_
  · refine KT.forIn_list (fun _ => J) fun x _ b => ?_
    refine (KT.forIn_list (fun _ => J) fun l _ b' => ?_).bind fun r => KT.pure _ fun s h => h
    exact kc.bind fun c => (KT.liftMem fun s hs p mm e => hf s c _ _ p mm hs e).bind fun p =>
      KT.pure _ fun _ h => h
  refine (KT.modify (Q := fun _ => J) fun s h => h).bind fun _ => ?_
  refine (Equiv.Ops.MemInvInitF4.KT.forIn_prefix (fun x => x.1 ∈ m.globals.toList) (fun _ _ => J)
    (fun pre x _ hx => ?_) (m.globals.toList.zip gs.toList) [] PUnit.unit
    (fun x hx => (List.of_mem_zip hx).1)).bind fun _ => KT.pure () fun _ h => h
  obtain ⟨g, p⟩ := x
  dsimp only at hx ⊢
  split
  · rename_i c hc
    refine (EntryF6LSet.kt_of_fixesId (hfix g hx c hc) J).bind fun v => ?_
    exact (KT.memWrite fun s hs _ e => hm s _ hs).bind fun _ => KT.pure _ fun _ h => ⟨_, rfl, h⟩
  · rename_i hc
    have := hsome g hx
    rw [hc] at this
    cases this


/-! ## The internal counter offset -/

omit [Who] in
/-- **The link's own initialisation draws are `startDraws`** (no `envp` in F4): `initModule lm`
makes `|startDraws m lm|` more internal choices than `initModule m`. -/
theorem initTicks_link {m : Module} {main start : Func} (hS : StartLinkWf.Shape m)
    (hty : main.ty = StartLinkWf.tyA ∨ main.ty = StartLinkWf.tyB) :
    Equiv.Whole.F6OracleTick.initTicks (Start.linkWith m main start false) =
      Equiv.Whole.F6OracleTick.initTicks m + (startDraws m (Start.linkWith m main start false)).length := by
  have henv := no_envp (start := start) hS hty
  have hg : (Start.linkWith m main start false).globals.size =
      m.globals.size + (if Start.needsErrno m then 1 else 0) := by
    simp only [Start.linkWith, hS.linkGlobals, Array.size_append]; split <;> simp
  have hf : (Start.linkWith m main start false).funcs.size = m.funcs.size + 1 := by
    simp [Start.linkWith]
  have hd : (Start.linkWith m main start false).decls.size =
      m.decls.size + (Start.startOps m main).length := by
    simp [Start.linkWith]
  have hsum : ((Start.linkWith m main start false).funcs.toList.map Func.addrCount).sum =
      (m.funcs.toList.map Func.addrCount).sum + start.addrCount := by
    simp [Start.linkWith]
  have hback : ((Start.linkWith m main start false).funcs.back?.map Func.addrCount).getD 0 =
      start.addrCount := by
    simp [Start.linkWith]
  unfold startDraws Equiv.Whole.F6OracleTick.initTicks
  simp only [henv, hg, hf, hd, hsum, hback]
  simp only [Bool.false_eq_true, ite_false, List.length_append, List.length_range',
    List.length_singleton, List.length_nil]
  have e1 : (m.funcs.toList.map fun x => x.addrCount) = m.funcs.toList.map Func.addrCount := rfl
  have e2 : ((Start.linkWith m main start false).funcs.back?.map Func.addrCount).getD 0 =
      start.addrCount := hback
  simp only [Start.linkWith, Array.back?_push, Option.map_some, Option.getD_some] at e2 ⊢
  rw [e1]
  split <;> omega


/-! ## The counters after the set-ups -/

/-- `mainArgsL`'s set-up: `argvSetupL`'s two internal choices for `i32(i32, ptr)`, none
otherwise. -/
theorem kt_mainArgsL_tick {file : String} {fn : Func} {args : M (List Val)} (k : Nat)
    (h : Equiv.Whole.mainArgsL file fn = .ok args) :
    KT (fun s => s.ticks.int = k) args (fun _ s => s.ticks.int =
      k + (if fn.ty == Equiv.Whole.F6OracleTick.argcTy then 2 else 0)) := by
  unfold Equiv.Whole.mainArgsL at h
  split at h
  · rename_i hty
    cases h
    have : (fn.ty == Equiv.Whole.F6OracleTick.argcTy) = true := hty
    simp only [this, ite_true]
    exact (Equiv.Whole.F6OracleTick.kt_argvSetupL_tick file k).bind fun _ =>
      KT.pure _ fun _ h => h
  · rename_i hty
    have : (fn.ty == Equiv.Whole.F6OracleTick.argcTy) = false := by
      simpa using hty
    simp only [this, Bool.false_eq_true, ite_false, Nat.add_zero]
    revert h
    generalize (List.mapM (m := Except String) _ fn.ty.params : Except String (List Val)) = r
    cases r with
    | error _ => intro h; cases h
    | ok vs => intro h; cases h; exact KT.pure _ fun _ h => by simpa using h

end

/-- Every global of an F4 module has an initialiser. -/
theorem initSome_of_corr {p : Equiv.Fragment.Prog} {m : Module} (hp : Equiv.Fragment.InF4 p)
    (hc : Equiv.Corr.CorrP p m) : ∀ g ∈ m.globals.toList, g.init.isSome = true := by
  have hM := Equiv.Ops.MemInvInitF4.modF4_of_inF4 hp hc
  intro gl hgl
  obtain ⟨g, -, hr⟩ := Equiv.Corr.forall2_mem_right hM.globals gl hgl
  obtain ⟨-, -, -, -, -, ⟨e, c, -, hci, -⟩, -⟩ := hr
  simp [hci]

/-- Every global of the start link of an F4 module has an initialiser (`errno`'s is `0`). -/
theorem linkInitSome {p : Equiv.Fragment.Prog} {m lm : Module} (hp : Equiv.Fragment.InF4 p)
    (hc : Equiv.Corr.CorrP p m) (hl : Start.link m = .ok lm) :
    ∀ g ∈ lm.globals.toList, g.init.isSome = true := by
  obtain ⟨main, start, rfl⟩ := Equiv.Whole.StartLinkInit.link_eq hl
  have hdb : Equiv.Corr.DeclsBuiltin m := Equiv.Corr.declsBuiltin_of_corr5 hc.1
    (Equiv.Whole.WalkLibLocalsF6.declOkD_of_inF6 hp.inF5.inF6)
  have hsome := initSome_of_corr hp hc
  have hg : (Start.linkWith m main start false).globals =
      m.globals ++ (if Start.needsErrno m then #[Start.errnoGlobal] else #[]) :=
    Equiv.Whole.StartLinkInit.linkGlobals_F4 hdb hsome
  intro g hgm
  rw [hg] at hgm
  have hmem : g ∈ m.globals.toList ∨ g = Start.errnoGlobal := by
    split at hgm <;> simp_all
  rcases hmem with h | rfl
  · exact hsome g h
  · rfl

/-- **The unlinked set-up's counters**: no environment answer; `initTicks m` internal choices,
and `argvSetupL`'s two for `i32(i32, ptr)`. -/
theorem ticks_unlinked {p : Equiv.Fragment.Prog} {m : Module} {file : String} {f : FnId}
    {args : M (List Val)} {o : Orc} {l : List Event} {c : CallTarget} {sU : St}
    (hp : Equiv.Fragment.InF4 p) (hc : Equiv.Corr.CorrP p m)
    (hst : Equiv.Whole.startL m file = some (f, args))
    (hrun : (Equiv.Whole.mainSetupG m f args).run o St.init = .ret l (.ok c, sU)) :
    sU.ticks.env = 0 ∧ ∃ fn, m.funcs[f]? = some fn ∧ sU.ticks.int =
      Equiv.Whole.F6OracleTick.initTicks m +
        (if fn.ty == Equiv.Whole.F6OracleTick.argcTy then 2 else 0) := by
  letI : Who := Who.main
  obtain ⟨fn, hfn, ha⟩ : ∃ fn, m.funcs[f]? = some fn ∧ Equiv.Whole.mainArgsL file fn = .ok args := by
    unfold Equiv.Whole.startL at hst
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hst
    obtain ⟨f₀, hf₀, fn, hfn, h⟩ := hst
    revert h
    split
    · rename_i a ha; intro h; cases h; exact ⟨fn, hfn, ha⟩
    · intro h; cases h
  have hE : KT (fun s => s.ticks.env = 0) (Equiv.Whole.mainSetupG m f args)
      (fun _ s => s.ticks.env = 0) := by
    unfold Equiv.Whole.mainSetupG
    refine (kt_initModule_env (Equiv.Whole.EntryF6LSet.initFixesId_of_corr hc)
      (initSome_of_corr hp hc) 0).bind fun _ => ?_
    refine KT.bind (R := fun _ s => s.ticks.env = 0) ?_ fun _ => KT.pure _ fun _ h => h
    exact kt_mainArgsL_keeps _ (fun s h => by
        show (HasTicks.ticks (HasTicks.bump s .int)).env = 0
        rw [HasTicks.ticks_bump]; exact h)
      (fun s mm h => by show (s.setMem mm).ticks.env = 0; rw [St.ticks_setMem]; exact h) ha
  have hI : KT (fun s => s.ticks.int = 0) (Equiv.Whole.mainSetupG m f args)
      (fun _ s => s.ticks.int = Equiv.Whole.F6OracleTick.initTicks m +
        (if fn.ty == Equiv.Whole.F6OracleTick.argcTy then 2 else 0)) := by
    unfold Equiv.Whole.mainSetupG
    refine (Equiv.Whole.F6OracleTick.kt_initModule_tick m 0).bind fun _ => ?_
    refine KT.bind (kt_mainArgsL_tick _ ha) fun _ => KT.pure _ fun _ h => by simpa using h
  have h1 := hE.run (o := o) (s := St.init) rfl
  have h2 := hI.run (o := o) (s := St.init) rfl
  rw [hrun] at h1 h2
  exact ⟨h1, fn, hfn, h2⟩

/-- **The linked set-up's counters**: `initTicks lm` internal choices, no environment answer. -/
theorem ticks_linked {p : Equiv.Fragment.Prog} {m lm : Module} {o : Orc} {l : List Event}
    {c : CallTarget} {s1 : St} (hp : Equiv.Fragment.InF4 p) (hc : Equiv.Corr.CorrP p m)
    (hl : Start.link m = .ok lm)
    (hrun : (Equiv.Whole.mainSetupG lm (Start.startFn lm) (pure [])).run o St.init =
      .ret l (.ok c, s1)) :
    s1.ticks.env = 0 ∧ s1.ticks.int = Equiv.Whole.F6OracleTick.initTicks lm := by
  letI : Who := Who.main
  have hE : KT (fun s => s.ticks.env = 0) (Equiv.Whole.mainSetupG lm (Start.startFn lm) (pure []))
      (fun _ s => s.ticks.env = 0) := by
    unfold Equiv.Whole.mainSetupG
    refine (kt_initModule_env (linkFixesId hp hc hl) (linkInitSome hp hc hl) 0).bind fun _ => ?_
    exact KT.bind (R := fun _ s => s.ticks.env = 0) (KT.pure _ fun _ h => h) fun _ =>
      KT.pure _ fun _ h => h
  have hI : KT (fun s => s.ticks.int = 0) (Equiv.Whole.mainSetupG lm (Start.startFn lm) (pure []))
      (fun _ s => s.ticks.int = Equiv.Whole.F6OracleTick.initTicks lm) := by
    unfold Equiv.Whole.mainSetupG
    refine (Equiv.Whole.F6OracleTick.kt_initModule_tick lm 0).bind fun _ => ?_
    exact KT.bind (R := fun _ s => s.ticks.int = Equiv.Whole.F6OracleTick.initTicks lm)
      (KT.pure _ fun _ h => by simpa using h) fun _ => KT.pure _ fun _ h => h
  have h1 := hE.run (o := o) (s := St.init) rfl
  have h2 := hI.run (o := o) (s := St.init) rfl
  rw [hrun] at h1 h2
  exact ⟨h1, h2⟩


/-! ## `tickI`, `tickE` at the init pair -/

/-- `startL`'s `main` is `mainOf?`'s. -/
theorem startL_mainOf {m : Module} {file : String} {f f' : FnId} {args : M (List Val)}
    {main : Func} (hst : Equiv.Whole.startL m file = some (f, args))
    (hmo : Start.mainOf? m = some (f', main)) : f = f' := by
  unfold Equiv.Whole.startL Equiv.Whole.mainIdx at hst
  unfold Start.mainOf? at hmo
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hst
  obtain ⟨f₀, hf₀, fn, hfn, h⟩ := hst
  have hf : f₀ = f := by
    revert h; split
    · intro h; cases h; rfl
    · intro h; cases h
  subst hf
  rw [hf₀] at hmo
  simp [hfn] at hmo
  exact hmo.1

/-- **The counters at the init pair** (shape-independent part): with `main` = `mainOf? m`, the
unlinked set-up's internal counter is `initTicks m` (+2 for `i32(i32, ptr)`), the linked set-up's
is `initTicks m + kI`; no environment answer on either side; and the environment offset `kE` is
the start answers' count (`0` for `i32()`, `2 + len` for `i32(i32, ptr)`). -/
theorem ticks_init {p : Equiv.Fragment.Prog} {m lm : Module} {file : String} {f : FnId}
    {args : M (List Val)} {o oL : Orc} {lU lL : List Event} {cU c1 : CallTarget} {sU s1 : St}
    (hp : Equiv.Fragment.InF4 p) (hc : Equiv.Corr.CorrP p m) (hl : Start.link m = .ok lm)
    (hst : Equiv.Whole.startL m file = some (f, args))
    (hU : (Equiv.Whole.mainSetupG m f args).run o St.init = .ret lU (.ok cU, sU))
    (hL : (Equiv.Whole.mainSetupG lm (Start.startFn lm) (pure [])).run oL St.init =
      .ret lL (.ok c1, s1)) :
    ∃ main, Start.mainOf? m = some (f, main) ∧
      sU.ticks.env = 0 ∧ s1.ticks.env = 0 ∧
      s1.ticks.int = Equiv.Whole.F6OracleTick.initTicks m + (Off.ofLink m lm file).kI ∧
      (main.ty = StartLinkWf.tyA → sU.ticks.int = Equiv.Whole.F6OracleTick.initTicks m ∧
        (Off.ofLink m lm file).kE = 0) ∧
      (main.ty = StartLinkWf.tyB → sU.ticks.int = Equiv.Whole.F6OracleTick.initTicks m + 2 ∧
        (Off.ofLink m lm file).kE = 2 + file.utf8ByteSize) := by
  have hF6 : Equiv.Fragment.InF6fr p := hp.inF5.inF6.inF6fr
  have hS := StartLinkWf.shape_of_F6fr hF6 hc.1
  obtain ⟨f', main', hmo', -, hty⟩ := StartLinkWf.mainOf_of_F6fr hF6 hc.2
  have hff := startL_mainOf hst hmo'
  subst hff
  obtain ⟨hEU, fn, hfn, hIU⟩ := ticks_unlinked hp hc hst hU
  obtain ⟨hEL, hIL⟩ := ticks_linked hp hc hl hL
  have hfm := StartLinkPrologue.mainOf?_get hmo'
  rw [hfm] at hfn
  cases hfn
  obtain ⟨f₂, main₂, hmo₂, hA, hB⟩ := StartLinkPrologue.shape_of_link m lm false hS hl
  rw [hmo'] at hmo₂
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hmo₂)
  obtain ⟨f₃, main₃, start, hmo₃, rfl⟩ := link_main hl
  rw [hmo'] at hmo₃
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hmo₃)
  refine ⟨main', hmo', hEU, hEL, ?_, fun ha => ⟨?_, ?_⟩, fun hb => ⟨?_, ?_⟩⟩
  · rw [hIL, initTicks_link hS hty]; rfl
  · rw [hIU, ha]; rfl
  · show (Start.answers _ [file] []).length = 0
    rw [(hA ha).2]; rfl
  · rw [hIU, hb]; rfl
  · show (Start.answers _ [file] []).length = _
    rw [(hB hb).2 file, Equiv.Whole.StartLinkStartOps.startVecAnswers_one]
    have hu := Equiv.Whole.StartLinkStartOps.utf8_length file
    simp at hu ⊢
    omega


/-! ## `errnoU`, `optL`, `errnoL` -/

/-- A module the start link accepts names no symbol `__llvm2lean.…`. -/
theorem refusal_globals {m : Module} (h : Start.refusal? m = none) :
    m.globals.any (fun g => g.name.startsWith "__llvm2lean.") = false := by
  unfold Start.refusal? at h
  cases hg : m.globals.any (fun g => g.name.startsWith "__llvm2lean.")
  · rfl
  · simp [hg] at h

/-- ... so it has no global named `Start.errnoName`. -/
theorem refusal_findErrno {m : Module} (h : Start.refusal? m = none) :
    m.globals.findIdx? (·.name == Start.errnoName) = none := by
  rw [Array.findIdx?_eq_none_iff]
  intro g hg
  rw [beq_eq_false_iff_ne]
  intro he
  have h1 := refusal_globals h
  rw [Array.any_eq_false] at h1
  obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem hg
  exact h1 i hi (by rw [he]; decide +kernel)

/-- **No `errno` object in the unlinked module.** -/
theorem errnoAddr_none {m : Module} (h : Start.refusal? m = none) (gs : Array Ptr) :
    Start.errnoAddr m gs = none := by
  unfold Start.errnoAddr
  rw [refusal_findErrno h]; rfl

/-- **`errnoU`**: the unlinked set-up records no `errno` object. -/
theorem errnoU_unlinked {m : Module} {file : String} {f : FnId}
    {args : M (List Val)} {o : Orc} {l : List Event} {c : CallTarget} {sU : St}
    (hr : Start.refusal? m = none) (hst : Equiv.Whole.startL m file = some (f, args))
    (hrun : (Equiv.Whole.mainSetupG m f args).run o St.init = .ret l (.ok c, sU)) :
    sU.addrs.errno = none := by
  letI : Who := Who.main
  obtain ⟨fn, ha⟩ : ∃ fn, Equiv.Whole.mainArgsL file fn = .ok args := by
    unfold Equiv.Whole.startL at hst
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hst
    obtain ⟨f₀, -, fn, -, h⟩ := hst
    revert h
    split
    · rename_i a ha; intro h; cases h; exact ⟨fn, ha⟩
    · intro h; cases h
  have hk : KT (fun _ => True) (Equiv.Whole.mainSetupG m f args)
      (fun _ s => s.addrs.errno = none) := by
    unfold Equiv.Whole.mainSetupG
    refine ((kt_initModule_addrs m).conseq (Q' := fun _ s => s.addrs.errno = none)
      (fun _ h => h) fun _ s h => by rw [h.1]; exact errnoAddr_none hr _).bind fun _ => ?_
    refine KT.bind (R := fun _ s => s.addrs.errno = none) ?_ fun _ => KT.pure _ fun _ h => h
    exact kt_mainArgsL_keeps _ (fun s h => h) (fun s mm h => h) ha
  have := hk.run (o := o) (s := St.init) trivial
  rw [hrun] at this
  exact this

/-- A module with a function that is not `optnone` is not all-`optnone`. -/
theorem allOptnone_false {lm : Module} {i : Nat} {fn : Func} (h : lm.funcs[i]? = some fn)
    (ho : fn.attrs.optnone = false) : lm.allOptnone = false := by
  unfold Module.allOptnone
  rw [Array.all_eq_false]
  obtain ⟨hi, he⟩ := Array.getElem?_eq_some_iff.1 h
  exact ⟨i, hi, by rw [he, ho]; decide⟩

/-- **The linked set-up's address table**: `errno` and `allOptnone` as `initModule lm` set them. -/
theorem addrs_linked {lm : Module} {o : Orc} {l : List Event} {c : CallTarget} {s1 : St}
    (hrun : (Equiv.Whole.mainSetupG lm (Start.startFn lm) (pure [])).run o St.init =
      .ret l (.ok c, s1)) :
    s1.addrs.errno = Start.errnoAddr lm s1.addrs.globals ∧ s1.addrs.allOptnone = lm.allOptnone := by
  letI : Who := Who.main
  obtain ⟨l1, hi⟩ := Equiv.Whole.StartLinkRel.ExtraReach.setup_initModule hrun
  have := (kt_initModule_addrs lm).run (o := o) (s := St.init) trivial
  rw [hi] at this
  exact this


/-- The arithmetic of `Cut.ren` (over `Nat`, so `omega` reads it; `BlockId` is `Nat`). -/
theorem ren_ne_succ_aux (b g e f d lab s sl : Nat) (he : 1 ≤ e) :
    (if b ≤ g then b
     else if b ≤ g + f then b + e
     else if b ≤ g + f + d then b + e + 1
     else if b ≤ g + f + d + lab then b + e + 1 + s
     else b + e + 1 + s + sl) ≠ g + 1 := by
  intro h
  split at h
  · omega
  split at h
  · omega
  split at h
  · omega
  split at h <;> omega

/-- `c.g + 1` is an extra when the link adds a global. -/
theorem extra_errno {c : Cut} (he : 1 ≤ c.e) : c.extra (c.g + 1) := by
  refine ⟨?_, fun b h => ?_⟩
  · show c.g + 1 < 1 + c.g + c.e + c.f + 1 + c.d + c.s + c.lab + c.sl
    omega
  exact ren_ne_succ_aux b c.g c.e c.f c.d c.lab c.s c.sl he h

/-- **`errnoL`**: the linked set-up's `errno` object, if any, is block `c.g + 1`, an extra (the
link's global just past `m`'s; `m` names none, `refusal?`). -/
theorem errnoL_linked {p : Equiv.Fragment.Prog} {m lm : Module} {o : Orc} {l : List Event}
    {cl : CallTarget} {s1 : St} (hp : Equiv.Fragment.InF4 p) (hc : Equiv.Corr.CorrP p m)
    (hr : Start.refusal? m = none) (hl : Start.link m = .ok lm)
    (hrun : (Equiv.Whole.mainSetupG lm (Start.startFn lm) (pure [])).run o St.init =
      .ret l (.ok cl, s1)) :
    ∀ q, s1.addrs.errno = some q → (Cut.ofLink m lm).extra q.blk := by
  letI : Who := Who.main
  intro q hq
  rw [(addrs_linked hrun).1] at hq
  obtain ⟨main, start, rfl⟩ := Equiv.Whole.StartLinkInit.link_eq hl
  have hM := Equiv.Ops.MemInvInitF4.modF4_of_inF4 hp hc
  obtain ⟨-, hI, -, -⟩ := Equiv.Ops.InitModuleNoOomF4.premises hM
    (Equiv.Ops.InitModuleNoOomF4.noAlign_of_inF4 hp)
    (Equiv.Corr.globalsSmallD_of_inF4D (Equiv.Corr.lower_F4 p hp))
  have hdb : Equiv.Corr.DeclsBuiltin m := Equiv.Corr.declsBuiltin_of_corr5 hc.1
    (Equiv.Whole.WalkLibLocalsF6.declOkD_of_inF6 hp.inF5.inF6)
  have hg : (Start.linkWith m main start false).globals =
      m.globals ++ (if Start.needsErrno m then #[Start.errnoGlobal] else #[]) :=
    Equiv.Whole.StartLinkInit.linkGlobals_F4 hdb (initSome_of_corr hp hc)
  have hmem : ∀ g ∈ (Start.linkWith m main start false).globals.toList,
      g ∈ m.globals.toList ∨ g = Start.errnoGlobal := by
    intro g h
    rw [hg] at h
    split at h <;> simp_all
  have heval : ∀ g ∈ (Start.linkWith m main start false).globals.toList, ∀ c, g.init = some c →
      ∃ v, (letI : Who := Who.main; (Const.eval c : M Val)) = pure v := by
    intro g h c hc'
    rcases hmem g h with h | rfl
    · obtain ⟨v, hv, -⟩ := hI g h c hc'; exact ⟨v, hv⟩
    · obtain ⟨v, hv, -⟩ := Equiv.Whole.StartLinkInit.errno_init c hc'; exact ⟨v, hv⟩
  obtain ⟨l1, hi⟩ := Equiv.Whole.StartLinkRel.ExtraReach.setup_initModule hrun
  obtain ⟨ps, mG, mC, hG, -, hps, -⟩ := Equiv.Ops.MemInvInitF4.initModule_run_inv heval hi
  obtain ⟨hpl, -, -, hGm⟩ := hG.blocks
  -- the index of `errno` in the linked globals
  unfold Start.errnoAddr at hq
  simp only [bind, Option.bind] at hq
  split at hq
  · cases hq
  rename_i i hfi
  dsimp only at hq
  split at hq
  rotate_left
  · cases hq
  obtain ⟨hil, hname, -⟩ := Array.findIdx?_eq_some_iff_getElem.1 hfi
  have hni : ¬ i < m.globals.size := by
    intro hlt
    have h1 := refusal_globals hr
    rw [Array.any_eq_false] at h1
    apply h1 i hlt
    have hgi : (Start.linkWith m main start false).globals[i] = m.globals[i] := by
      simp only [hg]; rw [Array.getElem_append_left hlt]
    rw [hgi] at hname
    rw [beq_iff_eq.1 hname]; decide +kernel
  have hsz : (Start.linkWith m main start false).globals.size ≤ m.globals.size + 1 := by
    rw [hg]; split <;> simp
  have hieq : i = m.globals.size := by omega
  subst hieq
  have hcg : (Cut.ofLink m (Start.linkWith m main start false)).g = m.globals.size := rfl
  have hce : 1 ≤ (Cut.ofLink m (Start.linkWith m main start false)).e := by
    show 1 ≤ (Start.linkWith m main start false).globals.size - m.globals.size
    omega
  have hi' : m.globals.size < (Start.linkWith m main start false).globals.toList.length := by
    simpa using hil
  obtain ⟨hp', x, hpx, -⟩ := hGm _ hi'
  have hq' : ps[m.globals.size]'hp' = q := by
    have := Array.getElem?_eq_some_iff.1 hq
    obtain ⟨hlt, hget⟩ := this
    have e1 : s1.addrs.globals[m.globals.size] = ps[m.globals.size]'hp' := by
      simp only [← hps, Array.getElem_toList]
    rw [← e1, hget]
  rw [← hq', hpx]
  have h0 : St.init.mem.blocks.size = 1 := rfl
  rw [h0, Nat.add_comm, ← hcg]
  exact extra_errno hce

/-- The start function is not `optnone` (its attributes are the default ones). -/
theorem startFunc_optnone {n f : Nat} {main start : Func} {ops : List Libc.StartFn}
    {envs : List GlobalId} (hs : Start.startFunc n f main ops envs = some start) :
    start.attrs.optnone = false := by
  unfold Start.startFunc at hs
  dsimp only at hs
  revert hs
  split <;> (try split) <;> intro hs <;>
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hs
  all_goals obtain ⟨a, -, rfl⟩ := hs
  all_goals rfl

/-- The linked module is not all-`optnone` (its start function is not). -/
theorem optL_link {m lm : Module} {sc : Bool} (hl : Start.link m sc = .ok lm) :
    lm.allOptnone = false := by
  obtain ⟨f, main, start, -, hs, rfl⟩ := Equiv.Whole.StartLinkPrologue.link_parts hl
  refine allOptnone_false (i := m.funcs.size) (fn := start) ?_ (startFunc_optnone hs)
  simp [Start.linkWith]

/-- **`optL`**: so neither is the linked set-up's address table. -/
theorem optL_linked {m lm : Module} {o : Orc} {l : List Event} {c : CallTarget} {s1 : St}
    (hl : Start.link m = .ok lm)
    (hrun : (Equiv.Whole.mainSetupG lm (Start.startFn lm) (pure [])).run o St.init =
      .ret l (.ok c, s1)) :
    s1.addrs.allOptnone = false := by
  rw [(addrs_linked hrun).2]; exact optL_link hl

end Equiv.Whole.StartLinkRInitBook
