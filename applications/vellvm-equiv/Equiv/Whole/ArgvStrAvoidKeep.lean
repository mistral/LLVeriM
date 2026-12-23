import Equiv.Whole.ArgvStrAvoidCases
import Equiv.Whole.WalkLibLocalsF6
import Equiv.Ops.AddrsKeep
import Equiv.Whole.UBFreeOracleIndepBEnv
import Equiv.Whole.UBFreeOracleIndepBMemJ
import Equiv.Whole.EntryF6LSet
import Equiv.Whole.ArgvStrLink
import Equiv.Whole.MemF6InitF6

/-!
# `argv` avoidance: F6, F7 and the bound across a machine step and the set-up

These are the whole-step lemmas `ArgvStrAvoid`'s cases take for three of `StrAvAt`'s fields, over
`machineT` rather than per case.

- **The bound** (`size_step`): a continuing machine step never shrinks the block table. With
  `bound_start`, `sb + 1 < size` holds at every reached configuration.
- **F6, the address table** (`strAddrs_step`): a continuing step leaves `Addrs` unchanged.
  `AddrsKeep` gives this for `init`, `fnStep`, `fnResume`; `akeeps_envStep` adds the environment
  step for a module whose declarations are builtins (`DeclsBuiltin`, from `CorrP` and `InF6`), and
  `akeeps_envResume` the environment's resume. `envEscape` writes only memory.
- **F7, the stack** (`strStack_step`): no frame owns `sb` or `sb + 1` after the step if none did
  before and `sb + 1` is below the block count. The walk `kq_*` is `CallKept`'s walker (`Owned.lean`)
  for the invariant `KQ N S`: the ids `S` are below `N ≤ size`, and no frame owns one of them. A
  step pushes a frame only with fresh blocks (at or above the old count) or moves existing owned
  ids, so an id below the count that no frame owned stays unowned.
- **The set-up** (`bound_start`, `strAddrs_start`, `strStack_start`): `mainSetupG`'s run is
  `initModule` then `argvSetupL "todo"` (`mainSetupG_split`). By determinism it continues
  `StrCtx`'s `initModule` run at `s1`, whose frames are empty and whose address table is below
  `sb = s1.mem.blocks.size` (`kt_initModule_FF`). `argvSetupL` adds the blocks `sb` and `sb + 1`
  (`argvSetupL_inv`) and keeps the table and the frames.

The step lemmas have `StepAt`'s binders; `hx` is not needed and is not a premise. Only `strAddrs_step`
uses `hc` (for `DeclsBuiltin`).
-/

open Std.WP Lean.Order
open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq.Keep

open LLVM2Lean.IR.CallKept MemInst
variable {w : Who}

/-- **The walked invariant**: the ids `S` are below `N`, the block count is at least `N`, and no
frame owns an id of `S`. -/
def KQ (N : Nat) (S : List BlockId) (g : Glob) : Prop :=
  (∀ b ∈ S, b < N) ∧ N ≤ g.blocks.size ∧ ∀ b ∈ g.owned, b ∈ S → False

variable {N : Nat} {S : List BlockId}

theorem KQ.callKept {g g' : Glob} (h : KQ N S g) (hk : CallKept g g') : KQ N S g' :=
  ⟨h.1, Nat.le_trans h.2.1 hk.grel.count, fun b hb => h.2.2 b (hk.owned_eq ▸ hb)⟩

/-! ## The memory steps that move a frame -/

/-- The general shape: blocks only grow, and every owned id is old-owned or below the new count. -/
theorem kq_of {g g' : Glob} (h : KQ N S g) (hc : g.blocks.size ≤ g'.blocks.size)
    (ho : ∀ b ∈ g'.owned, b ∈ g.owned ∨ g.blocks.size ≤ b) : KQ N S g' :=
  ⟨h.1, Nat.le_trans h.2.1 hc, fun b hb hbS => (ho b hb).elim (fun h' => h.2.2 b h' hbS)
    fun hle => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (h.1 b hbS) (Nat.le_trans h.2.1 hle))⟩

theorem kq_popFrame {mm mm' : Mem} (h : KQ N S (globOf mm)) (hp : mm.popFrame = .ok mm') :
    KQ N S (globOf mm') := by
  unfold Mem.popFrame at hp
  cases hf : mm.frames with
  | nil => rw [hf] at hp; cases hp
  | cons fr frs =>
    rw [hf] at hp; cases hp
    refine kq_of h (by simp [globOf, Mem.size_endAll]) fun b hb => .inl ?_
    simp only [Glob.owned, globOf] at hb ⊢
    rw [hf, List.flatMap_cons, List.mem_append]; exact .inr hb

theorem kq_charged {mm : Mem} {n : Nat} (h : KQ N S (globOf mm)) :
    KQ N S (globOf (charged mm n)) := h

theorem kq_pushFrameB {mm mm' : Mem} {cfg : SemCfg} {f : Nat} (h : KQ N S (globOf mm))
    (hp : mm.pushFrameB cfg f = .ok mm') : KQ N S (globOf mm') := by
  unfold Mem.pushFrameB at hp
  obtain rfl := charge_ok hp
  refine kq_of h (by simp [globOf, Mem.pushFrame]) fun b hb => .inl ?_
  simpa [Glob.owned, globOf, Mem.pushFrame] using hb

theorem kq_alloca {mm mm' : Mem} {size align c : Nat} {d : Bool} {p : Ptr}
    (h : KQ N S (globOf mm)) (ha : mm.alloca size align d c = .ok (p, mm')) :
    KQ N S (globOf mm') := by
  obtain ⟨fr, frs, x, hf, -, -, rfl, rfl⟩ := Mem.alloca_eq_ok ha
  refine kq_of h (by simp [globOf]) fun b hb => ?_
  simp only [Glob.owned, globOf, List.flatMap_cons, List.mem_append, List.mem_cons] at hb
  rcases hb with (rfl | hb) | hb
  · exact .inr (by simp [globOf])
  · refine .inl ?_
    simp only [Glob.owned, globOf, hf, List.flatMap_cons, List.mem_append]
    exact .inl hb
  · refine .inl ?_
    simp only [Glob.owned, globOf, hf, List.flatMap_cons, List.mem_append]
    exact .inr hb

theorem kq_charge {mm mm' : Mem} {B : Option Nat} {n : Nat} (h : KQ N S (globOf mm))
    (hc : mm.charge B n = .ok mm') : KQ N S (globOf mm') := by
  obtain rfl := charge_ok hc
  exact kq_charged h

theorem kq_stacksave {mm mm' : Mem} {c : Nat} {p : Ptr} (h : KQ N S (globOf mm))
    (hs : mm.stacksave c = .ok (p, mm')) : KQ N S (globOf mm') := by
  obtain ⟨x, fr, frs, hf, rfl⟩ := stacksave_ok hs
  refine kq_of h (by simp [globOf]) fun b hb => ?_
  simp only [Glob.owned, globOf, List.flatMap_cons, List.mem_append, List.mem_cons] at hb
  rcases hb with (rfl | hb) | hb
  · exact .inr (by simp [globOf])
  · refine .inl ?_
    simp only [Glob.owned, globOf, hf, List.flatMap_cons, List.mem_append]
    exact .inl hb
  · refine .inl ?_
    simp only [Glob.owned, globOf, hf, List.flatMap_cons, List.mem_append]
    exact .inr hb

theorem kq_stackrestore {mm mm' : Mem} {tok : PPtr} (h : KQ N S (globOf mm))
    (hs : mm.stackrestore tok = .ok mm') : KQ N S (globOf mm') := by
  rw [stackrestore_eq] at hs
  cases hf : mm.frames with
  | nil =>
    rw [hf] at hs
    cases tok <;> simp [restorePlan] at hs
  | cons top frs =>
    rw [hf] at hs
    cases hp : restorePlan (top :: frs) tok with
    | error e => rw [hp] at hs; cases hs
    | ok r =>
      obtain ⟨bs, F, u⟩ := r
      rw [hp] at hs
      cases hs
      obtain ⟨top', rfl, -, hsub⟩ := restorePlan_top hp
      refine kq_of h (by simp [globOf, Mem.size_endAll]) fun b hb => .inl ?_
      simp only [Glob.owned, globOf, List.flatMap_cons, List.mem_append] at hb
      simp only [Glob.owned, globOf, hf, List.flatMap_cons, List.mem_append]
      exact hb.imp_left (hsub b)

/-- A `tail` call's hide and reveal set flags only. -/
theorem kq_hideFrame {fn : Func} {ρ : Env} {hd : Bool} :
    KT (fun s => KQ N S (globOf s.mem)) (hideFrame fn ρ hd)
      (fun _ s => KQ N S (globOf s.mem)) :=
  KT.intro fun s₀ hs₀ => (hideFrame_mem fn ρ hd s₀).conseq (fun _ h => h) fun _ s ⟨L, hs⟩ => by
    rw [hs]
    have hkm := callKept_setNoModRef
      (hideAll (byvalBlks fn ρ) hd (hideAll (CallKept.topBlks s₀.mem) hd s₀.mem)) L hd
    refine kq_of hs₀ ((grel_hideAll _ _ _ |>.trans (grel_hideAll _ _ _)).trans hkm.grel).count
      fun b hb => .inl ?_
    simpa only [Glob.owned, hkm.frames, frames_hideAll] using hb


/-! ## The primitives

A step that keeps `CallKept` keeps `OwnedLt` (`OwnedLt.callKept`), so each obligation is
`kt_step` with `kq_ext` plus the leaves above. -/

/-- `OwnedLt` of the current state is extended by `CallKept`: the side condition of
`Keeps.kt_bind`. -/
theorem kq_ext (s₀ s : St) (h : KQ N S (globOf s₀.mem))
    (hk : CallKept (globOf s₀.mem) (globOf s.mem)) : KQ N S (globOf s.mem) :=
  KQ.callKept h hk

/-- A computation that keeps `CallKept` keeps `OwnedLt`. -/
theorem kq_keeps {α : Type} {x : M α} (hx : Keeps x) :
    KT (fun s => KQ N S (globOf s.mem)) x (fun _ s => KQ N S (globOf s.mem)) :=
  hx.kt fun _ _ _ h hk => KQ.callKept h hk

/-- One step of an `OwnedLt` proof of a `do` block (`kt_step` with `kq_ext`). -/
local macro "kq_step" : tactic => `(tactic| kt_step kq_ext)

/-- **Leaving a function** (`popFrame`) keeps `OwnedLt`. -/
theorem kq_popFrameM :
    KT (fun s => KQ N S (globOf s.mem)) IR.popFrame (fun _ s => KQ N S (globOf s.mem)) := by
  rw [popFrame_mem]
  exact KT.bind (R := fun _ s => KQ N S (globOf s.mem))
    (KT.memWrite fun _ h _ hm => kq_popFrame h hm) fun _ => KT.modify fun _ h => h

/-- An `alloca` keeps `OwnedLt` (`kq_alloca`). -/
theorem kq_allocaReq (size align : Nat) (sd : Bool) (c : Nat) :
    KT (fun s => KQ N S (globOf s.mem)) (liftMem fun x => x.alloca size align sd c)
      (fun _ s => KQ N S (globOf s.mem)) :=
  KT.liftMem fun _ h _ _ hm => kq_alloca h hm

/-- A store keeps `OwnedLt` (`callKept_storeVia`). -/
theorem kq_storeReq (sp : AccSpace) (t : Ty) (p : PPtr) (v : Val) (a : Nat) :
    KT (fun s => KQ N S (globOf s.mem)) (memWrite fun x => x.storeVia sp t p v a)
      (fun _ s => KQ N S (globOf s.mem)) :=
  KT.memWrite fun _ h _ hm => KQ.callKept h (callKept_storeVia hm)

/-- A state update outside the memory keeps `OwnedLt`. -/
theorem kq_modify (f : St → St) (hf : ∀ s, (f s).mem = s.mem) :
    KT (fun s => KQ N S (globOf s.mem)) (modify f : M Unit) (fun _ s => KQ N S (globOf s.mem)) :=
  KT.modify fun s h => by rw [hf s]; exact h

/-- **A variadic definition's areas keep `OwnedLt`** (`vaBuild`): two `alloca`s, the activation's
record. -/
theorem kq_vaBuild (pr : VaPrep) :
    KT (fun s => KQ N S (globOf s.mem)) (vaBuild pr : M VaRec)
      (fun _ s => KQ N S (globOf s.mem)) := by
  unfold vaBuild
  simp only [access_mem, memAccess_alloca]
  repeat' (first
    | with_reducible exact KT.pure _ fun _ h => h
    | ((with_reducible refine KT.modify ?_) <;> (intro _ h; exact h))
    | ((with_reducible refine (kq_modify _ ?_).bind fun _ => ?_) <;> try (intro _; rfl))
    | with_reducible refine Keeps.chooseInt.kt_bind kq_ext fun _ => ?_
    | with_reducible refine (kq_allocaReq _ _ _ _).bind fun _ => ?_
    | split
    | dsimp only)

/-- **The activation's areas** (`vaAreas`) keep `OwnedLt`. -/
theorem kq_vaAreas :
    KT (fun s => KQ N S (globOf s.mem)) (vaAreas : M (VaRec × Option VaPrep))
      (fun _ s => KQ N S (globOf s.mem)) := by
  unfold vaAreas
  repeat' (first
    | with_reducible exact KT.pure _ fun _ h => h
    | with_reducible refine (kq_vaBuild _).bind fun _ => ?_
    | with_reducible exact KT.unsupported _
    | with_reducible refine Keeps.get.kt_bind kq_ext fun _ => ?_
    | split
    | dsimp only)

/-- **`va_start` keeps `OwnedLt`**: its checks keep `CallKept`, its first run makes the areas
(`kq_vaAreas`), then the tag's store. -/
theorem kq_vaStartExec (p : Val) :
    KT (fun s => KQ N S (globOf s.mem)) (vaStartExec p : M Unit)
      (fun _ s => KQ N S (globOf s.mem)) := by
  unfold vaStartExec
  simp only [access_mem, memAccess_store]
  repeat' (first
    | with_reducible exact KT.pure _ fun _ h => h
    | ((with_reducible refine KT.modify ?_) <;> (intro _ h; exact h))
    | with_reducible exact KT.ub_bind _
    | with_reducible exact KT.ub _
    | with_reducible refine CallKept.keeps_asPtr.kt_bind kq_ext fun _ => ?_
    | with_reducible refine Keeps.get.kt_bind kq_ext fun _ => ?_
    | with_reducible refine CallKept.keeps_checkEffect.discard.kt_bind kq_ext fun _ => ?_
    | with_reducible refine CallKept.keeps_checkR.kt_bind kq_ext fun _ => ?_
    | with_reducible refine kq_vaAreas.bind fun _ => ?_
    | with_reducible refine (kq_storeReq _ _ _ _ _).bind fun _ => ?_
    | with_reducible refine CallKept.keeps_vaFill.kt_bind kq_ext fun _ => ?_
    | with_reducible exact kq_keeps CallKept.keeps_vaFill
    | split
    | dsimp only)

/-- **An intrinsic keeps `OwnedLt`**: `stacksave`, `stackrestore` and `va_start` move the innermost
frame (`kq_stacksave`, `kq_stackrestore`, `kq_vaStartExec`), every other intrinsic
keeps `CallKept` (`CallKept.keeps_intrinsicExec`). -/
theorem kq_intrinsic (i : Intrinsic) (args : List Val) (fty : FnTy) (cfg : SemCfg) :
    KT (fun s => KQ N S (globOf s.mem)) (Intrinsic.exec i args fty cfg)
      (fun _ s => KQ N S (globOf s.mem)) := by
  by_cases h₃ : i = .vaStart
  · subst h₃
    rcases args with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> delta Intrinsic.exec <;> dsimp only
    · exact kq_keeps (Keeps.throwIllFormed _)
    · exact (kq_vaStartExec a).bind fun _ => KT.pure _ fun _ h => h
    · exact kq_keeps (Keeps.throwIllFormed _)
  by_cases h₁ : i = .stacksave
  · subst h₁
    rcases args with _ | ⟨a, rest⟩ <;> delta Intrinsic.exec <;> dsimp only
    · exact Keeps.chooseInt.kt_bind kq_ext fun c =>
        (KT.liftMem fun _ hs _ _ hm => kq_stacksave hs hm).bind fun _ =>
          KT.pure _ fun _ h => h
    · exact kq_keeps (Keeps.throwIllFormed _)
  by_cases h₂ : i = .stackrestore
  · subst h₂
    rcases args with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> delta Intrinsic.exec <;> dsimp only
    · exact kq_keeps (Keeps.throwIllFormed _)
    · exact CallKept.keeps_asPtr.kt_bind kq_ext fun q =>
        (KT.memWrite fun _ hs _ hm => kq_stackrestore hs hm).bind fun _ =>
          KT.pure _ fun _ h => h
    · exact kq_keeps (Keeps.throwIllFormed _)
  exact kq_keeps (CallKept.keeps_intrinsicExec h₁ h₂ h₃)

/-- **`allocaStep`** keeps `OwnedLt`: the charge moves counters only, the new block is the next
id. -/
theorem kq_allocaStep (cfg : SemCfg) (ρ : Env) (static sd : Bool) (t : Ty) (cw : Nat)
    (count : Opd) (align : Nat) :
    KT (fun s => KQ N S (globOf s.mem)) (allocaStep cfg ρ static sd t cw count align)
      (fun _ s => KQ N S (globOf s.mem)) := by
  unfold allocaStep
  simp only [stackWrite_charge]
  refine CallKept.keeps_opdEval.kt_bind kq_ext fun _ => ?_
  refine CallKept.keeps_asInt.kt_bind kq_ext fun _ => ?_
  refine CallKept.keeps_getDefined.kt_bind kq_ext fun _ => ?_
  repeat' (first
    | exact KT.bind (R := fun _ s => KQ N S (globOf s.mem))
        (KT.memWrite fun _ h _ hm => kq_charge h hm) fun _ =>
        KT.bind (R := fun _ s => KQ N S (globOf s.mem))
          (KT.liftMem fun _ h _ _ hm => kq_alloca h hm) fun _ => KT.pure _ fun _ h => h
    | kq_step)

/-- **A call's arguments** keep `OwnedLt`: the checks and the copies keep `CallKept`, the copies'
charge moves counters only. -/
theorem kq_evalCallArgs {cfg : SemCfg} {n : Nat} {ρ : Env} {ps : List ParamAttrs} {i : Nat}
    {as : List Arg} {pend : Option String} :
    KT (fun s => KQ N S (globOf s.mem)) (evalCallArgs cfg n ρ ps i as pend)
      (fun _ s => KQ N S (globOf s.mem)) := by
  unfold evalCallArgs
  refine (CallKept.keeps_checkCallArgs i as).kt_bind kq_ext fun _ => ?_
  refine (CallKept.keeps_checkStoreBacks _).kt_bind kq_ext fun _ => ?_
  refine (CallKept.keeps_raiseRefused _).kt_bind kq_ext fun _ => ?_
  refine (KT.chargeCopies (Q' := fun _ s => KQ N S (globOf s.mem)) (fun _ _ h => h)
    fun _ h _ hm => kq_charge h hm).bind fun _ => ?_
  exact kq_keeps (CallKept.keeps_makeCopies _ _)

/-- A `tail` `va_start`'s tag check (`vaTailTag`): a hide, a check, a reveal. -/
theorem kq_vaTailTag (fn : Func) (ρ : Env) (tl : Bool) (i : Intrinsic) (args : List Val) :
    KT (fun s => KQ N S (globOf s.mem)) (vaTailTag fn ρ tl i args : M Unit)
      (fun _ s => KQ N S (globOf s.mem)) := by
  unfold vaTailTag
  repeat' (first
    | with_reducible exact KT.pure _ fun _ h => h
    | with_reducible exact kq_hideFrame
    | with_reducible refine kq_hideFrame.bind fun _ => ?_
    | with_reducible refine CallKept.keeps_checkR.kt_bind kq_ext fun _ => ?_
    | split)

/-- **`beginCall`** keeps `OwnedLt`: an intrinsic, with the hide and reveal of a `tail` memory
intrinsic around it, and the checks and copies of the arguments. -/
theorem kq_beginCall (cfg : SemCfg) (m : Module) (fn : Func) (ρ : Env) (c : Call) :
    KT (fun s => KQ N S (globOf s.mem)) (beginCall cfg m fn ρ c)
      (fun _ s => KQ N S (globOf s.mem)) := by
  unfold beginCall
  repeat' (first
    | with_reducible exact KT.pure _ fun _ h => h
    | with_reducible refine kq_evalCallArgs.bind fun _ => ?_
    | with_reducible refine (kq_vaTailTag _ _ _ _ _).bind fun _ => ?_
    | with_reducible refine (CallKept.keeps_checkCallArgs _ _).kt_bind kq_ext fun _ => ?_
    | with_reducible refine (CallKept.keeps_checkStoreBacks _).kt_bind kq_ext fun _ => ?_
    | with_reducible refine kq_hideFrame.bind fun _ => ?_
    | with_reducible refine (kq_intrinsic _ _ _ _).bind fun _ => ?_
    | with_reducible exact KT.unsupported_bind _
    | rw [bind_assoc]
    | kq_step)

/-- **`leave`** keeps `OwnedLt`: the parameters' ends keep `CallKept`, the `captures` check of
the result reads the state, then the pop (LLVM2Lean dropped the `noalias` entry-mark
check, `KT.noaliasEnteredM`, as in `KeptWalk.kw_leave`). -/
theorem kq_leave (fn : Func) (ρ : Env) (r : Ret) :
    KT (fun s => KQ N S (globOf s.mem)) (leave fn ρ r) (fun _ s => KQ N S (globOf s.mem)) := by
  cases r with
  | unwind e =>
    unfold leave
    dsimp only
    repeat' (first
      | exact kq_popFrameM.bind fun _ => KT.pure _ fun _ h => h
      | kq_step)
  | ret v =>
    unfold leave
    dsimp only
    refine CallKept.keeps_vaExit.kt_bind kq_ext fun _ => ?_
    split
    · exact KT.ub_bind _
    refine (CallKept.keeps_exitParams _ _).kt_bind kq_ext fun _ => ?_
    refine (KT.retCapturedM _ _).bind fun _ => ?_
    refine kq_popFrameM.bind fun _ =>
      KT.bind (R := fun _ s => KQ N S (globOf s.mem)) ?_ fun _ => KT.pure _ fun _ h => h
    split
    · refine KT.get.bind fun _ => ?_
      split
      · exact KT.unsupported _
      · exact KT.pure _ fun _ h => h.2
    · exact KT.pure _ fun _ h => h

/-- **One step of a defined function's frame keeps `OwnedLt`.** -/
theorem kq_fnStep (cfg : SemCfg) (m : Module) (fr : FnFrame) :
    KT (fun s => KQ N S (globOf s.mem)) (fnStep cfg m fr) (fun _ s => KQ N S (globOf s.mem)) := by
  unfold IR.fnStep
  repeat' (first
    | with_reducible exact KT.pure _ fun _ h => h
    | with_reducible exact kq_leave _ _ _
    | with_reducible refine kq_hideFrame.bind fun _ => ?_
    | with_reducible refine (kq_beginCall _ _ _ _ _).bind fun _ => ?_
    | with_reducible refine (kq_allocaStep _ _ _ _ _ _ _ _).bind fun _ => ?_
    | with_reducible refine CallKept.keeps_checkResume.kt_bind kq_ext fun _ => ?_
    | with_reducible refine (checkInstEffect_keeps _ _).kt_bind kq_ext fun _ => ?_
    | with_reducible refine (inst_exec_keeps _ _ _ _ _ _).kt_bind kq_ext fun _ => ?_
    | kq_step)

/-- **`fnResume` keeps `OwnedLt`**, on every path: a `tail` call's reveal, a returned call's
result, the unwound call's arguments, and unwinding past the frame (`exitParams`, then the pop). -/
theorem kq_fnResume (m : Module) (fr : FnFrame) (r : Ret) :
    KT (fun s => KQ N S (globOf s.mem)) (fnResume m fr r) (fun _ s => KQ N S (globOf s.mem)) := by
  unfold fnResume
  refine (KT.releaseCopies (Q' := fun _ s => KQ N S (globOf s.mem)) (fun _ _ h => h)
    fun _ h => h).bind fun _ => ?_
  repeat' (first
    | with_reducible exact KT.pure _ fun _ h => h
    | with_reducible refine kq_hideFrame.bind fun _ => ?_
    | with_reducible refine kq_popFrameM.bind fun _ => ?_
    | with_reducible refine CallKept.keeps_padFor.kt_bind kq_ext fun _ => ?_
    | with_reducible refine (CallKept.keeps_unwindArgs _ _).kt_bind kq_ext fun _ => ?_
    | with_reducible refine (CallKept.keeps_unwindCopies _ _).kt_bind kq_ext fun _ => ?_
    | kq_step)

/-- **`envResume` keeps `OwnedLt`**: it writes `escaped` flags and state outside the memory
(`envResume_kept`'s steps). -/
theorem kq_envResume (e : EnvFrame) (r : Ret) :
    KT (fun s => KQ N S (globOf s.mem)) (EnvFrame.resume e r)
      (fun _ s => KQ N S (globOf s.mem)) := by
  unfold EnvFrame.resume; simp only [wholeMem_mem]
  cases r with
  | ret v =>
    dsimp only
    split
    · refine Keeps.kt_bind (Keeps.modify ?_) kq_ext fun _ => KT.pure _ fun _ h => h
      intro; rfl
    · exact KT.pure _ fun _ h => h
    · refine (KT.get (P := fun s => KQ N S (globOf s.mem))).bind fun s₁ => ?_
      refine KT.conseq (P := fun s => KQ N S (globOf s.mem)) ?_ (fun _ h => h.2)
        (fun _ _ h => h)
      split
      · exact KT.unsupported_bind _
      · simp only [pure_bind]
        refine Keeps.kt_bind (Keeps.modify ?_) kq_ext fun _ => ?_
        · intro; rfl
        refine Keeps.kt_bind (Keeps.modify ?_) kq_ext fun _ => ?_
        · intro; rfl
        refine Keeps.kt_bind (Keeps.memWrite ?_) kq_ext fun _ => KT.pure _ fun _ h => h
        intro mm mm' h
        cases h; exact callKept_escapeVal mm v
  | unwind _ =>
    dsimp only
    split
    · exact Keeps.kt_bind (Keeps.emit _) kq_ext fun _ => KT.throw _
    · exact KT.throw _

/-- **The environment step keeps `OwnedLt`**: it keeps `CallKept` (`keepsR_envStep`), callbacks,
the built-ins and exit processing included. -/
theorem kq_envStep (cfg : SemCfg) (m : Module) (e : EnvFrame) :
    KT (fun s => KQ N S (globOf s.mem)) (envStep cfg m e) (fun _ s => KQ N S (globOf s.mem)) :=
  (keepsR_envStep cfg m e).kt fun _ _ _ h _ hk => KQ.callKept h hk

/-- **Entering a defined function keeps `OwnedLt`**: `initFn_kept`'s steps, with the push of an
empty frame (`kq_pushFrameB`). -/
theorem kq_initFn (cfg : SemCfg) (m : Module) (f : FnId) (args : List Val) (site : FnAttrs) :
    KT (fun s => KQ N S (globOf s.mem)) (initFn cfg m f args site)
      (fun _ s => KQ N S (globOf s.mem)) := by
  unfold initFn
  dsimp only
  refine (CallKept.keeps_func? m f).kt_bind kq_ext fun fn => ?_
  split
  · refine (Keeps.mapM_list fun _ _ => CallKept.keeps_checkAttrs _ _ _).kt_bind kq_ext fun _ => ?_
    refine (CallKept.keeps_enterActive m f).kt_bind kq_ext fun _ => ?_
    refine (CallKept.keeps_pushAct _).kt_bind kq_ext fun _ => ?_
    refine (CallKept.keeps_bindRoots _ _ _ _).kt_bind kq_ext fun _ => ?_
    refine KT.bind (R := fun _ s => KQ N S (globOf s.mem)) ?_ fun _ => KT.pure _ fun _ h => h
    exact KT.memWrite fun s h mm hm => kq_pushFrameB h hm
  · exact KT.throw_bind _

/-- **Entering a variadic definition keeps `OwnedLt`** (`vaInit`): the note taken, the layout
prepared, `kq_initFn`, then the layout recorded. -/
theorem kq_vaInit (cfg : SemCfg) (m : Module) (f : FnId) (args : List Val) (site : FnAttrs) :
    KT (fun s => KQ N S (globOf s.mem)) (vaInit cfg m f args site)
      (fun _ s => KQ N S (globOf s.mem)) := by
  unfold vaInit
  refine (CallKept.keeps_func? m f).kt_bind kq_ext fun fn => ?_
  refine CallKept.keeps_vaTakeCall.kt_bind kq_ext fun x => ?_
  split
  all_goals first
    | refine CallKept.keeps_vaPrep.kt_bind kq_ext fun _ => ?_
    | simp only [pure_bind]
  all_goals
    refine (kq_initFn cfg m f _ site).bind fun _ => ?_
    exact KT.bind (KT.modify fun _ h => h) fun _ => KT.pure _ fun _ h => h

/-- **`init` keeps `OwnedLt`**: a defined function's entry (`kq_initFn`, `kq_vaInit`), or
an environment frame, which pushes no memory frame. -/
theorem kq_init (cfg : SemCfg) (m : Module) (c : CallTarget) :
    KT (fun s => KQ N S (globOf s.mem)) (IR.init cfg m c) (fun _ s => KQ N S (globOf s.mem)) := by
  unfold IR.init
  split
  · dsimp only
    refine (CallKept.keeps_func? m _).kt_bind kq_ext fun _ => ?_
    split
    · exact KT.throw_bind _
    · refine (CallKept.keeps_func? m _).kt_bind kq_ext fun _ => ?_
      split
      · exact (kq_vaInit cfg m _ _ _).bind fun _ => KT.pure _ fun _ h => h
      · exact (kq_initFn cfg m _ _ _).bind fun _ => KT.pure _ fun _ h => h
  · exact (CallKept.keeps_decl? m _).kt_bind kq_ext fun _ => KT.pure _ fun _ h => h
  · exact KT.throw _

end Equiv.Whole.ArgvStrEq.Keep

namespace Equiv.Whole.ArgvStrEq.Keep
open LLVM2Lean.IR.CallKept MemInst
variable {N : Nat} {S : List BlockId}

theorem kq_mstep {w : Who} (cfg : SemCfg) (m : Module) :
    ∀ ms : MState CallTarget CallFrame Ret, KT (fun s => KQ N S (globOf s.mem))
      (mstep (sem cfg m) ms) (fun _ s => KQ N S (globOf s.mem))
  | .call c _ => KT.map_same (kq_init cfg m c)
  | .exec (.fn fr) _ => KT.map_same (kq_fnStep cfg m fr)
  | .exec (.env e) _ => KT.map_same (kq_envStep cfg m e)
  | .ret _ [] => KT.pure _ fun _ h => h
  | .ret r (.fn fr :: _) => KT.map_same (kq_fnResume m fr r)
  | .ret r (.env e :: _) => KT.map_same (kq_envResume e r)

theorem kq_machineT {m : Module} {o : Orc} {x x' : MCfg} {l : List Event}
    (hm : machineT {} m o x = .ret l (.inl x')) (h : KQ N S (globOf x.2.mem)) :
    KQ N S (globOf x'.2.mem) := by
  have h1 := machineT_inl hm
  have hk := (kq_mstep (N := N) (S := S) (w := Who.main) {} m x.1).run (o := o) (s := x.2) h
  rw [h1] at hk
  exact hk

end Equiv.Whole.ArgvStrEq.Keep

namespace Equiv.Whole.ArgvStrEq
open LLVM2Lean.IR.CallKept MemInst Keep

theorem size_step {m : Module} {o : Orc} {x x' : MCfg} {l : List Event}
    (hm : machineT {} m o x = .ret l (.inl x')) :
    x.2.mem.blocks.size ≤ x'.2.mem.blocks.size := by
  have h0 : KQ x.2.mem.blocks.size [] (globOf x.2.mem) := by
    unfold KQ
    refine ⟨?_, ?_, ?_⟩
    · intro _ hb; cases hb
    · simp [globOf]
    · intro _ _ hb; cases hb
  have h := kq_machineT hm h0
  simpa [globOf] using h.2.1

theorem strStack_step {m : Module} {o : Orc} {x x' : MCfg} {l : List Event} {sb : BlockId}
    (hm : machineT {} m o x = .ret l (.inl x')) (hb : sb + 1 < x.2.mem.blocks.size)
    (hS : StrStack sb x.2.mem) : StrStack sb x'.2.mem := by
  have h0 : KQ x.2.mem.blocks.size (argvBlks sb) (globOf x.2.mem) := by
    unfold KQ
    refine ⟨fun b hb' => ?_, by simp [globOf], fun b hbo hbS => ?_⟩
    · have : b = sb ∨ b = sb + 1 := by simpa [argvBlks] using hb'
      rcases this with rfl | rfl
      · exact Nat.lt_of_succ_lt hb
      · exact hb
    · simp only [Glob.owned, globOf, List.mem_flatMap] at hbo
      obtain ⟨fr, hfr, hbf⟩ := hbo
      exact hS fr hfr b hbf hbS
  have h := kq_machineT hm h0
  intro fr hfr b hbf hbS
  exact h.2.2 b (by simp only [Glob.owned, globOf, List.mem_flatMap]; exact ⟨fr, hfr, hbf⟩) hbS

end Equiv.Whole.ArgvStrEq

namespace Equiv.Whole.ArgvStrEq

open Equiv.Whole (ReachL mainIdx mainSetupG)
open Equiv.Whole.GlueF6Full (argcArgsL)

section
open LLVM2Lean.IR.CallKept
variable {w : Who}

theorem akeeps_envResume (e : EnvFrame) (r : Ret) :
    Fixes StG.addrs (EnvFrame.resume e r : M (CallFrame ⊕ Ret)) := by
  open Equiv.Ops.AddrsKeep in
  cases r <;> unfold EnvFrame.resume <;> simp only [wholeMem_mem] <;> keeps

open Equiv.Ops.AddrsKeep Equiv.Whole.UBFreeOracleIndepB in
attribute [local semwalk] ekeeps_withLimits ekeeps_beginExit ekeeps_prelude ekeeps_builtinResult
  ekeeps_checkArgs ekeeps_exec_malloc ekeeps_exec_free ekeeps_exec_puts ekeeps_exec_putchar

theorem akeeps_exitStep (m : Module) (e : EnvFrame) (how : EnvExit) :
    Fixes StG.addrs (exitStep m e how : M StepRes) := by
  open Equiv.Ops.AddrsKeep in
  unfold exitStep; keeps

theorem akeeps_envStep (cfg : SemCfg) {m : Module} (hdb : Equiv.Corr.DeclsBuiltin m)
    (e : EnvFrame) : Fixes StG.addrs (envStep cfg m e : M StepRes) := by
  open Equiv.Ops.AddrsKeep in
  unfold envStep
  cases he : e.exit with
  | some how => exact akeeps_exitStep m e how
  | none =>
    dsimp only
    cases hd : m.decls[e.decl]? with
    | none =>
      have : m.decl? e.decl = throwIllFormed "call: no such declaration" := by
        unfold Module.decl?; rw [hd]
      rw [this]
      refine Fixes.of_run fun o s l r s' h => ?_
      have h0 : (throwIllFormed "call: no such declaration" : M Decl).run o s =
          .ret [] (.error (.illFormed "call: no such declaration"), s) := rfl
      rw [SemM.run_bind, h0] at h
      simp at h
      rw [h.2.2]
    | some dc =>
      obtain ⟨f, hb, hf⟩ := hdb _ _ hd
      have : m.decl? e.decl = pure dc := by unfold Module.decl?; rw [hd]
      rw [this, pure_bind, hb]
      dsimp only
      rcases hf with rfl | rfl | rfl | rfl <;> keeps

end

theorem addrs_step {m : Module} (hdb : Equiv.Corr.DeclsBuiltin m) {o : Orc} {x x' : MCfg}
    {l : List Event} (hm : machineT {} m o x = .ret l (.inl x')) : x'.2.addrs = x.2.addrs := by
  letI : Who := Who.main
  have h := machineT_inl hm
  obtain ⟨c, s⟩ := x
  obtain ⟨c', s'⟩ := x'
  simp only at h ⊢
  match c, h with
  | .call cc st, h =>
    obtain ⟨_, h1, -⟩ := run_map_ok h
    exact (Equiv.Ops.AddrsKeep.akeeps_init {} m cc).run h1
  | .exec (.fn fr) st, h =>
    obtain ⟨_, h1, -⟩ := run_map_ok h
    exact (Equiv.Ops.AddrsKeep.akeeps_fnStep {} m fr).run h1
  | .exec (.env e) st, h =>
    obtain ⟨_, h1, -⟩ := run_map_ok h
    exact (akeeps_envStep {} hdb e).run h1
  | .ret r [], h =>
    simp [mstep, SemM.run_pure] at h
  | .ret r (.fn fr :: st), h =>
    obtain ⟨_, h1, -⟩ := run_map_ok h
    exact (Equiv.Ops.AddrsKeep.akeeps_fnResume m fr r).run h1
  | .ret r (.env e :: st), h =>
    obtain ⟨_, h1, -⟩ := run_map_ok h
    exact (akeeps_envResume e r).run h1

section
variable {m : Module} {f : FnId} {o : Orc} {sb : BlockId} (hc : AvCtx m f o sb) {x : MCfg}
  (hx : ReachL m f (argcArgsL "todo") o x) {l : List Event} {x' : MCfg}
  (hm : machineT {} m o x = .ret l (.inl x'))
include hc hm

theorem strAddrs_step : StrAddrs sb x.2.addrs → StrAddrs sb x'.2.addrs := by
  obtain ⟨p, fn, l1, s1, hS, -, -, -⟩ := hc
  have hdb := Equiv.Corr.declsBuiltin_of_corr5 hS.2.1.1
    (Equiv.Whole.WalkLibLocalsF6.declOkD_of_inF6 hS.1)
  rw [addrs_step hdb hm]; exact id
end
end Equiv.Whole.ArgvStrEq

namespace Equiv.Whole.ArgvStrEq.Keep

open LLVM2Lean.IR.CallKept Equiv.Ops.MemInvInitF4
open Equiv.Whole.UBFreeOracleIndepB (FLt FAddrsLt FLt.succ FLt.push initGlobal_frames)

theorem alloc_frames {m m' : Mem} {size al c : Nat} {kind : Kind} {lv : Live} {u l : Bool}
    {sp : AddrSpace} {r : Region} {cp : Bool} {p : Ptr}
    (e : m.alloc size al kind lv c u l sp r cp = .ok (p, m')) :
    m'.frames = m.frames ∧ p.blk = m.blocks.size ∧ m'.blocks.size = m.blocks.size + 1 := by
  obtain ⟨x, -, rfl, rfl⟩ := Mem.alloc_eq_ok e
  exact ⟨rfl, rfl, by simp⟩

theorem allocGlobal_frames {m m' : Mem} {size al c : Nat} {ro u : Bool} {sp : AddrSpace}
    {r : Region} {p : Ptr} (e : m.allocGlobal size al ro c u sp r = .ok (p, m')) :
    m'.frames = m.frames ∧ p.blk = m.blocks.size ∧ m'.blocks.size = m.blocks.size + 1 := by
  unfold Mem.allocGlobal at e; exact alloc_frames e

theorem allocFunc_frames {m m' : Mem} {c : Nat} {u l : Bool} {p : Ptr}
    (e : m.allocFunc c u l = .ok (p, m')) :
    m'.frames = m.frames ∧ p.blk = m.blocks.size ∧ m'.blocks.size = m.blocks.size + 1 := by
  unfold Mem.allocFunc at e; exact alloc_frames e

section
variable [Who]

/-- `allocCode` keeps `frames = []` and a fact about the block count that a new block keeps. -/
theorem kt_allocCode_FF (R : Nat → Prop) (hR : ∀ n, R n → R (n + 1)) (n : Nat) (u : Nat → Bool) :
    KT (fun s => s.mem.frames = [] ∧ R s.mem.blocks.size) (IR.allocCode n u : M _)
      (fun ps s => s.mem.frames = [] ∧ R s.mem.blocks.size ∧ FLt s.mem.blocks.size ps.toList) := by
  unfold IR.allocCode
  dsimp only
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp only [access_mem, memAccess]
  refine ((KT.forIn_list (fun ps s => s.mem.frames = [] ∧ R s.mem.blocks.size ∧
      FLt s.mem.blocks.size ps.toList) fun x _ b => ?_).conseq
    (fun s h => ⟨h.1, h.2, fun p hp => by simp at hp⟩) fun _ _ h => h).bind
    fun ps => KT.pure ps fun _ h => h
  refine KT.chooseInt'.bind fun c => ?_
  refine (KT.liftMem (Q := fun p s => s.mem.frames = [] ∧ R s.mem.blocks.size ∧
      FLt s.mem.blocks.size (b.push p).toList) fun s hs a mm e => ?_).bind
    fun p => KT.pure _ fun _ h => h
  obtain ⟨s₀, ⟨h1, h2, h3⟩, rfl⟩ := hs
  obtain ⟨j1, j2, j3⟩ := allocFunc_frames e
  refine ⟨j1.trans h1, ?_, ?_⟩
  · show R mm.blocks.size
    rw [j3]; exact hR _ h2
  · show FLt mm.blocks.size _
    rw [j3]; exact h3.push j2

/-- **`initModule` of a related module keeps `frames = []`**, and every entry of the address table
it records is a block below the final block count (`kt_initModule_FJ` without `FJ`'s memory facts,
with `initFixesId_of_corr` for the initialisers). -/
theorem kt_initModule_FF {m : Module}
    (hfix : ∀ g ∈ m.globals.toList, ∀ c, g.init = some c → Fixes (id : St → St) (Const.eval c : M Val)) :
    KT (fun s => s.mem.frames = []) (IR.initModule m : M Unit)
      (fun _ s => s.mem.frames = [] ∧ FAddrsLt s.addrs s.mem.blocks.size) := by
  unfold IR.initModule
  dsimp only
  rw [← Array.forIn_toList]
  simp only [access_mem, memAccess]
  split
  · exact KT.unsupported _
  refine KT.bind (R := fun gs s => s.mem.frames = [] ∧ FLt s.mem.blocks.size gs.toList) ?_
    fun gs => ?_
  · refine (KT.forIn_list (fun gs s => s.mem.frames = [] ∧ FLt s.mem.blocks.size gs.toList)
      fun g _ gs => ?_).conseq (fun s h => ⟨h, fun p hp => by simp at hp⟩) fun _ _ h => h
    refine KT.chooseInt'.bind fun c => ?_
    refine (KT.liftMem (Q := fun p s => s.mem.frames = [] ∧
      FLt s.mem.blocks.size (gs.push p).toList) fun s hs p mm e => ?_).bind
      fun p => KT.pure _ fun s h => h
    obtain ⟨s₀, ⟨h1, h2⟩, rfl⟩ := hs
    obtain ⟨j1, j2, j3⟩ := allocGlobal_frames e
    refine ⟨j1.trans h1, ?_⟩
    show FLt mm.blocks.size _
    rw [j3]; exact h2.push j2
  refine (KT.conseq (kt_allocCode_FF (fun n => FLt n gs.toList) (fun _ h => h.succ) _ _)
    (fun s h => h) fun _ _ h => h).bind fun funcs => ?_
  refine (KT.conseq (kt_allocCode_FF (fun n => FLt n gs.toList ∧ FLt n funcs.toList)
    (fun _ h => ⟨h.1.succ, h.2.succ⟩) _ _) (fun s h => ⟨h.1, h.2.1, h.2.2⟩)
    fun _ _ h => h).bind fun decls => ?_
  let I : List ((FnId × Label) × Ptr) → St → Prop := fun bl s => s.mem.frames = [] ∧
    (FLt s.mem.blocks.size gs.toList ∧ FLt s.mem.blocks.size funcs.toList ∧
      FLt s.mem.blocks.size decls.toList) ∧ FLt s.mem.blocks.size (bl.map (·.2))
  refine KT.bind (R := I) ?_ fun bl => ?_
  · refine (KT.forIn_list I fun x _ b => ?_).conseq
      (fun s h => ⟨h.1, ⟨h.2.1.1, h.2.1.2, h.2.2⟩, fun p hp => by simp at hp⟩) fun _ _ h => h
    refine (KT.forIn_list I fun l _ b' => ?_).bind fun r => KT.pure _ fun s h => h
    refine KT.chooseInt'.bind fun c => ?_
    refine (KT.liftMem (Q := fun p s => I (((x.2, l), p) :: b') s) fun s hs a mm e => ?_).bind
      fun p => KT.pure _ fun s h => h
    obtain ⟨s₀, ⟨h1, ⟨h2, h3, h4⟩, h5⟩, rfl⟩ := hs
    obtain ⟨j1, j2, j3⟩ := allocFunc_frames e
    refine ⟨j1.trans h1, ?_, ?_⟩
    · show FLt mm.blocks.size _ ∧ FLt mm.blocks.size _ ∧ FLt mm.blocks.size _
      rw [j3]; exact ⟨h2.succ, h3.succ, h4.succ⟩
    · show FLt mm.blocks.size _
      rw [j3]
      intro q hq
      simp only [List.map_cons, List.mem_cons] at hq
      rcases hq with hq | hq
      · subst hq; exact Nat.lt_succ_of_le (Nat.le_of_eq j2)
      · exact Nat.lt_succ_of_lt (h5 q hq)
  refine (KT.modify (Q := fun _ s => s.mem.frames = [] ∧ FAddrsLt s.addrs s.mem.blocks.size)
    fun s ⟨h1, ⟨h2, h3, h4⟩, h5⟩ => ⟨h1, h2, h3, h4, h5⟩).bind fun _ => ?_
  refine (KT.forIn_list (fun _ s => s.mem.frames = [] ∧ FAddrsLt s.addrs s.mem.blocks.size)
    fun x hx _ => ?_).bind fun _ => KT.pure () fun s h => h
  obtain ⟨g, p⟩ := x
  have hgm : g ∈ m.globals.toList := (List.of_mem_zip hx).1
  dsimp only
  split
  · rename_i c hc
    refine (Equiv.Whole.EntryF6LSet.kt_of_fixesId (hfix g hgm c hc) _).bind fun v => ?_
    refine (KT.memWrite (Q := fun _ s => s.mem.frames = [] ∧ FAddrsLt s.addrs s.mem.blocks.size)
      fun s hs mm e => ?_).bind fun _ => KT.pure _ fun s h => h
    refine ⟨(initGlobal_frames e).trans hs.1, ?_⟩
    show FAddrsLt s.addrs mm.blocks.size
    rw [Equiv.Ops.MemInvInitF4.initGlobal_blocks e]; exact hs.2
  · -- `init = none`: the environment's bytes (`chooseEnvs`, `Val.ofEnv`; `IR/Sem/Run.lean:172-175`)
    refine (KT.conseq (ST.toKT (LLVM2Lean.IR.Sound.ST.chooseEnvs
      (P := fun s => s.mem.frames = [] ∧ FAddrsLt s.addrs s.mem.blocks.size) (fun _ h => h)
      g.ty.allocSize)) (fun _ h => h) fun _ _ h => h.2).bind fun ks => ?_
    refine (KT.memWrite (Q := fun _ s => s.mem.frames = [] ∧ FAddrsLt s.addrs s.mem.blocks.size)
      fun s hs mm e => ?_).bind fun _ => KT.pure _ fun s h => h
    refine ⟨(initGlobal_frames e).trans hs.1, ?_⟩
    show FAddrsLt s.addrs mm.blocks.size
    rw [Equiv.Ops.MemInvInitF4.initGlobal_blocks e]; exact hs.2

end
end Equiv.Whole.ArgvStrEq.Keep

namespace Equiv.Whole.ArgvStrEq

open Equiv.Whole (ReachL mainIdx mainSetupG)
open Equiv.Whole.GlueF6Full (argcArgsL)

theorem mainSetupG_split {m : Module} {f : FnId} {o : Orc} {l : List Event} {c : CallTarget}
    {s : St} (hrun : (mainSetupG m f (argcArgsL "todo")).run o St.init = .ret l (.ok c, s)) :
    ∃ l1 s1, (letI : Who := Who.main; (IR.initModule m : M Unit)).run o St.init =
        .ret l1 (.ok (), s1) ∧
      ∃ l2 v, (letI : Who := Who.main; (Equiv.Sim.L.argvSetupL "todo" : M Val)).run o s1 =
        .ret l2 (.ok v, s) := by
  letI : Who := Who.main
  unfold mainSetupG at hrun
  rw [SemM.run_bind] at hrun
  rcases h1 : (IR.initModule m : M Unit).run o St.init with ⟨l1, ⟨r1, s1⟩⟩ | d
  · rw [h1] at hrun
    cases r1 with
    | error e => simp at hrun
    | ok u =>
      simp only [T.ret_bind] at hrun
      refine ⟨l1, s1, rfl, ?_⟩
      simp only [argcArgsL, bind_assoc, pure_bind] at hrun
      rw [SemM.run_bind] at hrun
      rcases h2 : (Equiv.Sim.L.argvSetupL "todo" : M Val).run o s1 with ⟨l2, ⟨r2, s2⟩⟩ | d2
      · rw [h2] at hrun
        cases r2 with
        | error e => simp at hrun
        | ok v =>
          simp at hrun
          obtain ⟨-, -, rfl⟩ := hrun
          exact ⟨l2, v, rfl⟩
      · rw [h2] at hrun; simp at hrun
  · rw [h1] at hrun; simp at hrun


open Equiv.Ops.MemInvInitF4
open Equiv.Whole.UBFreeOracleIndepB (FLt FAddrsLt)
open Equiv.Whole.F6 (oracleOf6)

/-- The facts of `StartCase`'s run that F6, F7 and the bound need: the set-up's state has the
address table and the empty frame list of `initModule`'s state `s1`, two blocks more, and every
address-table entry below `s1`'s block count. -/
theorem start_facts {m : Module} {f : FnId} {o : Orc} {sb : BlockId} (hc : AvCtx m f o sb)
    {l : List Event} {c : CallTarget} {s : St}
    (hrun : (mainSetupG m f (argcArgsL "todo")).run o St.init = .ret l (.ok c, s)) :
    s.mem.blocks.size = sb + 2 ∧ FAddrsLt s.addrs sb ∧ s.mem.frames = [] := by
  letI : Who := Who.main
  obtain ⟨p, fn, l1, s1, hS, rfl, rfl, -⟩ := hc
  obtain ⟨l1', s1', hi', l2, v, ha⟩ := mainSetupG_split hrun
  rw [hS.2.2.2.2.2.2] at hi'
  cases hi'
  have hk := (Keep.kt_initModule_FF (Equiv.Whole.EntryF6LSet.initFixesId_of_corr hS.2.1)).run
    (o := oracleOf6 p m "todo") (s := St.init) rfl
  rw [hS.2.2.2.2.2.2] at hk
  obtain ⟨hf, hA⟩ := hk
  have := (argvSetupL_inv s1.mem s1.addrs).run (o := oracleOf6 p m "todo") (s := s1) ⟨rfl, rfl⟩
  rw [ha] at this
  obtain ⟨hAs, pl', c', c2', str', m1', mB', -, e1', e2', e3'⟩ := this
  obtain ⟨-, hsz1, -, -⟩ := allocGlobal_eq e1'
  obtain ⟨-, hsz2, -, -⟩ := allocGlobal_eq e2'
  refine ⟨?_, hAs ▸ hA, ?_⟩
  · rw [e3', LLVM2Lean.IR.Mem.blocks_writeBytes, hsz2, LLVM2Lean.IR.Mem.blocks_writeBytes, hsz1]
  · rw [e3', LLVM2Lean.IR.Mem.frames_writeBytes, (Keep.allocGlobal_frames e2').1,
      LLVM2Lean.IR.Mem.frames_writeBytes, (Keep.allocGlobal_frames e1').1, hf]

section
variable {m : Module} {f : FnId} {o : Orc} {sb : BlockId} (hc : AvCtx m f o sb)
  {l : List Event} {c : CallTarget} {s : St}
  (hrun : (mainSetupG m f (argcArgsL "todo")).run o St.init = .ret l (.ok c, s))
include hc hrun

theorem bound_start : sb + 1 < s.mem.blocks.size := by
  rw [(start_facts hc hrun).1]; exact Nat.lt_succ_self _

theorem strAddrs_start : StrAddrs sb s.addrs := by
  obtain ⟨-, ⟨hg, hf, hd, hb⟩, -⟩ := start_facts hc hrun
  have key : ∀ q : Ptr, q.blk < sb → q.blk ∉ argvBlks sb := fun q h hq => by
    simp only [argvBlks, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with hq | hq <;> rw [hq] at h
    · exact Nat.lt_irrefl _ h
    · exact Nat.lt_irrefl _ (Nat.lt_of_succ_lt h)
  refine ⟨fun q hq => key q (hg q (by simpa using hq)), fun q hq => key q (hf q (by simpa using hq)),
    fun q hq => key q (hd q (by simpa using hq)), fun e he => key e.2 (hb e.2 (List.mem_map_of_mem he))⟩

theorem strStack_start : StrStack sb s.mem := by
  intro fr hfr
  rw [(start_facts hc hrun).2.2] at hfr
  cases hfr
end

end Equiv.Whole.ArgvStrEq
