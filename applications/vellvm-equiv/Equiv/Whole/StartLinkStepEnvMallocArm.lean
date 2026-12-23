import Equiv.Whole.StartLinkStepEnvMalloc
import Equiv.Whole.StartLinkSizeGeU

/-!
# `stepSim_stmt .env`: the `malloc` arm, `envCase_malloc` (option (4))

`envCase_malloc : EnvCase (QFn .malloc)` (`StartLinkStepEnv`), under the kit's three named statements
(`ActsReachU_stmt`, `AttrsReachU_stmt`, `StartActPlain_stmt`)
and `MallocRoomU` (`StartLinkMallocRoomU`, At form), all taken as named premises.

* **Arguments**: `malloc_args` (`EnvFrame.ArgsOk` and `malloc`'s prototype `ptr (i64)`).
* **`poison`**: the prelude's UB on both sides, state unchanged (`malloc_env_poison`).
* **`val nb`**:
  * the first draw is not `1` on both sides: `LibOk` (`h.lib`) unlinked; linked, `withStart`'s
    internal answers are `0` or `o`'s (`skipOwn`, `oL_int_ne_one`);
  * `nb ≤ PlaceOk.B < Mem.maxAlloc` and neither placement is `oom` (`MallocRoomU`,
    `PlaceOk.malloc_ne_oom`; linked `MemRen.malloc_ne_oom_L` with `ExtraBound`, `PairEB`'s second
    conjunct), so both placements succeed (`place_of_malloc_ne_oom`);
  * `hnext` and `0 < blocks.size` from `SizeGeU` (proved, `StartLinkSizeGeU.sizeGeU`), `Cut.ren`'s last
    arm (`Cut.ren_run`) and `MemRen.next`;
  * the memory step is `mallocMemStep` (`MemRen.malloc_ren`), the run `malloc_env_eq` on both sides.

No `sorry`.
-/

open LLVM2Lean LLVM2Lean.IR FVM
open Equiv.Whole.StartLinkRen
namespace Equiv.Whole.StartLinkStepEnvMalloc
open Equiv.Whole.StartLinkRel Equiv.Whole.StartLinkStepEnv Equiv.Whole.StartLinkStepEnvArms
open Equiv.Whole.StartLinkStepEnvKit Equiv.Whole.StartLinkStepEnvPutchar
set_option autoImplicit false

/-! ## The `poison` argument -/

section L
local instance : Who := Who.main
open Equiv.Ops.HeapSite

/-- `Libc.prelude` of `malloc` at a `poison` argument: UB. -/
theorem malloc_prelude_poison (e : EnvFrame) (dc : Decl) (o : Orc) (s : St)
    (hargs : e.args = [Val.poisonOf (.int 64)]) (hpa : ∀ a ∈ dc.paramAttrs, a = {}) :
    (Libc.prelude .malloc e dc : M (List Val)).run o s =
      .ret [] (.error (.ub "poison argument to a library function"), s) := by
  have hc : (checkArgs "library call argument" Libc.builtinChecks [] [Val.poisonOf (.int 64)] :
      M (List Val)).run o s = .ret [] (.ok [Val.poisonOf (.int 64)], s) := rfl
  have h1 : Val.hasPoisonList [Val.poisonOf (.int 64)] = true := rfl
  simp [Libc.prelude, hargs, checkArgs_empty _ _ hpa, SemM.run_bind, hc, h1]
  rfl

/-- `malloc`'s environment step at a `poison` argument: the prelude's UB. -/
theorem malloc_env_poison (m : Module) (e : EnvFrame) (dc : Decl) (o : Orc) (s : St)
    (hd : m.decls[e.decl]? = some dc) (hb : dc.builtin? = some .malloc)
    (hst : e.started = false) (hex : e.exit = none)
    (hargs : e.args = [Val.poisonOf (.int 64)]) (hpa : ∀ a ∈ dc.paramAttrs, a = {}) :
    (envStep {} m e : M StepRes).run o s =
      .ret [] (.error (.ub "poison argument to a library function"), s) := by
  have hrep : m.replaces? .malloc = none := rfl
  simp [envStep, hex, Module.decl?, hd, hb, hst, hrep, SemM.run_bind,
    malloc_prelude_poison e dc o s hargs hpa]

end L

/-! ## Arithmetic and placement helpers -/

/-- Past the initialisation `Cut.ren` is the run-block shift (its last arm). -/
theorem Cut.ren_run (c : Cut) {b : BlockId} (hb : c.initU ≤ b) :
    c.ren b = b + c.e + 1 + c.s + c.sl := by
  have hb' : 1 + c.g + c.f + c.d + c.lab ≤ (b : Nat) := hb
  unfold Cut.ren
  have h1 : ¬ (b : Nat) ≤ c.g := Nat.not_le.mpr (by omega)
  have h2 : ¬ (b : Nat) ≤ c.g + c.f := Nat.not_le.mpr (by omega)
  have h3 : ¬ (b : Nat) ≤ c.g + c.f + c.d := Nat.not_le.mpr (by omega)
  have h4 : ¬ (b : Nat) ≤ c.g + c.f + c.d + c.lab := Nat.not_le.mpr (by omega)
  simp only [h1, h2, h3, h4, ↓reduceIte]

/-- **`hnext`**: past the initialisation, the next unlinked block is renamed to the next linked one. -/
theorem hnext_of_size {c : Cut} {δ : Nat} {Z : List (BlockId × Nat)} {mU mL : Mem}
    (h : MemRen c.ren δ c.extra Z mU mL) (hs : c.initU ≤ mU.blocks.size) :
    c.ren (mU.blocks.size + 1) = mL.blocks.size + 1 := by
  rw [← h.next, Cut.ren_run c hs, Cut.ren_run c (Nat.le_succ_of_le hs), Nat.succ_eq_add_one]
  ac_rfl

/-- The linked memory has blocks when the unlinked one has at least `initU`. -/
theorem sizeL_pos {c : Cut} {δ : Nat} {Z : List (BlockId × Nat)} {mU mL : Mem}
    (h : MemRen c.ren δ c.extra Z mU mL) (hs : c.initU ≤ mU.blocks.size) :
    0 < mL.blocks.size := by
  rw [← h.next, Cut.ren_run c hs]
  omega

/-- A `malloc` of a size below `maxAlloc` that is not `oom` has placed its block. -/
theorem place_of_malloc_ne_oom {mm : Mem} {fam : Fam} {n c : Nat} (hn : n < Mem.maxAlloc)
    (h : mm.malloc fam n 16 true c ≠ .error .oom) : ∃ x, mm.place .alive n 16 c = some x := by
  cases hp : mm.place .alive n 16 c with
  | some x => exact ⟨x, rfl⟩
  | none =>
    exfalso
    apply h
    have hm : ¬ Mem.maxAlloc ≤ n := Nat.not_le.mpr (by omega)
    unfold Mem.malloc Mem.alloc
    simp only [Bool.not_true, Bool.false_or, hm, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [show max 16 1 = 16 from rfl, hp]

/-- The linked internal answers are never `1` when `o`'s are not: `withStart` answers the link's own
draws with `0` and the others with `o`'s (`skipOwn`). -/
theorem oL_int_ne_one {m lm : Module} {file : String} {o : Orc} (h : ∀ n, o.int n ≠ 1) (t : Nat) :
    (oL m lm file o).int t ≠ 1 := by
  show StartLink.skipOwn _ o.int t ≠ 1
  unfold StartLink.skipOwn
  split
  · decide
  · exact h _

/-! ## The arm -/

/-- **The `malloc` arm** of `stepSim_stmt .env`, under the kit's three named statements and
`MallocRoomU` (At form). -/
theorem envCase_malloc (hAc : ActsReachU_stmt) (hAt : AttrsReachU_stmt)
    (hSP : StartActPlain_stmt)
    (hRoom : ∀ (p : Equiv.Fragment.Prog) (m lm : Module) (file : String) (f : FnId)
      (args : M (List Val)) (o : Orc), Hyp p m lm file f args o → GlueF3.ArgcFileOk m file →
      MallocRoomU m lm file f args o) :
    EnvCase (QFn .malloc) := by
  have hSK := startActKinds_of_plain hSP
  intro p m lm file f args o h hA _hF δ Z sf xU xL e st hP hIn hx hQ hO hR
  obtain ⟨hex, hst, dc, hd, hb⟩ := hQ
  obtain ⟨stL, hxL, hSt⟩ := linked_env hR.cfg hx
  obtain ⟨cU, sU⟩ := xU
  obtain ⟨cL, sL⟩ := xL
  simp only at hx hxL
  subst hx hxL
  have hne : st ≠ [] := hIn
  have hReach : ReachL m f args (oU m lm file o) (.exec (.env e) st, sU) := hP.1.1
  have hpa := paramAttrsU h hA hd
  have hdL := decls_link h.link hd
  obtain ⟨v, hargs⟩ := malloc_args h hA hReach hne hd hb
  have hargsL : (renEnvFrame (Cut.ofLink m lm).ren e).args = [.int 64 v] := by
    simp [renEnvFrame, hargs]
  have hdL' : lm.decls[(renEnvFrame (Cut.ofLink m lm).ren e).decl]? = some dc := hdL
  have hstL : (renEnvFrame (Cut.ofLink m lm).ren e).started = false := hst
  have hexL : (renEnvFrame (Cut.ofLink m lm).ren e).exit = none := hex
  cases v with
  | poison =>
    have hpo : e.args = [Val.poisonOf (.int 64)] := hargs
    have hpoL : (renEnvFrame (Cut.ofLink m lm).ren e).args = [Val.poisonOf (.int 64)] := hargsL
    have hU := machineT_env_err m (oU m lm file o) e st sU sU _ _
      (malloc_env_poison m e dc _ sU hd hb hst hex hpo hpa)
    have hL := machineT_env_err lm (oL m lm file o) _ stL sL sL _ _
      (malloc_env_poison lm (renEnvFrame (Cut.ofLink m lm).ren e) dc _ sL hdL' hb hstL hexL hpoL
        hpa)
    refine ⟨fun l yU hy => ?_, fun l r hy => ?_, fun d hy => ?_⟩
    · rw [hU] at hy; cases hy
    · rw [hU] at hy; cases hy
      exact ⟨_, hL, rfl⟩
    · rw [hU] at hy; cases hy
  | val nb =>
    -- attributes and activations
    have hpl := hAt p m lm file f args o h e st sU hReach
    have ha : Equiv.Ops.HeapSite.EnvPlain e.attrs :=
      ⟨hpl.mem, hpl.noreturn, hpl.willreturn, hpl.fpEnv, hpl.returnsTwice⟩
    have haL : Equiv.Ops.HeapSite.EnvPlain (renEnvFrame (Cut.ofLink m lm).ren e).attrs := ha
    have hK : sU.acts.all (·.kindsFree) = true := kinds_of_plain (hAc p m lm file f args o h _ hReach)
    have hKL := kindsL_of_rel hR.st hK (hSK p m lm file f args o h _ hP.1.2)
    -- the room, the size and the block counts
    have hT : Equiv.Ops.PlaceOk.liveBytes sU.mem + nb.toNat ≤ Equiv.Ops.PlaceOk.B :=
      hRoom p m lm file f args o h hA o h.lib (.exec (.env e) st, sU) e st dc nb hReach rfl hst hex hd hb
        hargs
    have hB : Equiv.Ops.PlaceOk.B < Mem.maxAlloc := by
      simp only [Equiv.Ops.PlaceOk.B, Mem.maxAlloc]; decide
    have hA16 : (16 : Nat) ≤ Equiv.Ops.PlaceOk.B := by simp only [Equiv.Ops.PlaceOk.B]; decide
    have hmax : nb.toNat < Mem.maxAlloc := by omega
    have hsz : (Cut.ofLink m lm).initU ≤ sU.mem.blocks.size :=
      StartLinkSizeGeU.sizeGeU h _ hReach
    have hb0 : 0 < sU.mem.blocks.size := by
      have : 1 ≤ (Cut.ofLink m lm).initU := by unfold Cut.initU; omega
      omega
    have hb0L : 0 < sL.mem.blocks.size := sizeL_pos hR.st.mem hsz
    have hnext := hnext_of_size hR.st.mem hsz
    -- the draws
    have hokU : (oU m lm file o).int (HasTicks.tick sU .int) ≠ 1 := h.lib.1 _
    have hokL : (oL m lm file o).int (HasTicks.tick sL .int) ≠ 1 := oL_int_ne_one h.lib.1 _
    -- both placements succeed
    obtain ⟨xU, hpU⟩ := place_of_malloc_ne_oom hmax
      (Equiv.Ops.PlaceOk.malloc_ne_oom sU.mem .malloc true
        ((oU m lm file o).int (HasTicks.tick (HasTicks.bump sU .int) .int)) hT hA16)
    obtain ⟨xL, hpL⟩ := place_of_malloc_ne_oom hmax
      (MemRen.malloc_ne_oom_L hR.st.mem (extrasList (Cut.ofLink m lm))
        (hex_extrasList (Cut.ofLink m lm)) (extraBound_hE hP.2) .malloc true
        ((oL m lm file o).int (HasTicks.tick (HasTicks.bump sL .int) .int)) hT hA16)
    obtain ⟨pU, mU', mL', h1, h2, hS'⟩ := mallocMemStep hR.st hpU hpL hnext
    have hU := machineT_env_ok m (oU m lm file o) e st sU _ _ _
      (malloc_env_eq m e dc nb _ sU pU mU' hd hb hst hex ha hargs hpa hK (mayRunThreadsU h) hokU
        hmax hb0 h1)
    have hL := machineT_env_ok lm (oL m lm file o) _ stL sL _ _ _
      (malloc_env_eq lm (renEnvFrame (Cut.ofLink m lm).ren e) dc nb _ sL _ mL' hdL' hb hstL hexL
        haL hargsL hpa hKL (mayRunThreadsL h) hokL hmax hb0L h2)
    refine ⟨fun l yU hy => ?_, fun l r hy => ?_, fun d hy => ?_⟩
    · rw [hU] at hy; cases hy
      exact ⟨Z, _, hL, ⟨hS', by simp [renRet, renPPtr], hSt⟩⟩
    · rw [hU] at hy; cases hy
    · rw [hU] at hy; cases hy

end Equiv.Whole.StartLinkStepEnvMalloc
