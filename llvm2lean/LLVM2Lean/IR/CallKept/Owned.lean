import LLVM2Lean.IR.CallKept.Steps
import LLVM2Lean.IR.Sem.Exec

/-!
# Every frame-owned block exists, on every run

`callInst_freeCopy` (`IR/CallKept/Steps.lean`) discharges `freeCopy`'s guard at a call's end, stated
from `OwnedLt` at the call instruction's start: every block a frame owns is below the block count
(`Mem.Wf`'s `owned` clause on the global part; `IR/CallKept/Mem.lean`). The guard itself reads the
copy mark (`Mem.copyAt`), which needs no `OwnedLt`; `OwnedLt` is the state predicate of the layer
equivalence (`IR/CallKept/Layer.lean`). Nothing else gives `OwnedLt` at a state a run reaches. This
module proves that every step of the semantics keeps it, so that `freeCopy`'s guard holds at every
call instruction of every run; `IR/CallKept/Layer.lean` builds on it to run the whole semantics
through the memory layer (docs: what LLVM2Lean takes from FVM, "The semantics' memory steps through
the lens").

* **The memory steps that move a frame**: `pushFrameB` adds an empty frame, `popFrame` and
  `stackrestore` drop blocks, `alloca` and `stacksave` add the next id; a `tail` call's hide and
  reveal set flags only. Every other step keeps `CallKept`, which keeps `OwnedLt`
  (`OwnedLt.callKept`).
* **The primitives** (`ownedLt_init`, `ownedLt_fnStep`, `ownedLt_envStep`, `ownedLt_fnResume`,
  `ownedLt_envResume`): the `do` blocks of `CallKept`'s obligations, walked by `kt_step` with the
  steps above as leaves; the environment step in one line from `keepsR_envStep`. Module
  initialisation keeps `CallKept` (`keeps_initModule`), and the empty memory has no frame.
* **The run invariant** `ownedInv`: a `FrameInv` (`FVM/Core/Machine/Invariant.lean`, docs: what
  LLVM2Lean takes from FVM, "Frame invariants") with no ghost, the same assertion on calls, results
  and frames, and no fact on a suspended frame. So a call keeps `OwnedLt` (`Module.call_ownedLt`),
  and so does the machine from every configuration (`runM_ownedLt`, through `FrameInv.runM_call` and
  `FrameInv.contBig`), each of its steps (`mstep_ownedLt`), and every configuration a run reaches at
  fixed oracles (`machine_reach_ownedLt`). The reference run starts in it (`runAt_reach_ownedLt`).
* **`freeCopy`'s guard at every call instruction of a run** (`machine_callInst_freeCopy`,
  `runAt_callInst_freeCopy`): `callInst_freeCopy` at every frame step a run reaches.

No `Mem.Wf` is assumed: `OwnedLt` is the one clause of it that the layer equivalence carries.
-/

open Std.WP Lean.Order

namespace LLVM2Lean.IR.CallKept

open LLVM2Lean FVM LLVM2Lean.IR MemInst
variable {w : Who}

/-! ## The memory steps that move a frame -/

/-- The general shape: blocks only grow, and every owned id is old-owned or below the new count. -/
theorem ownedLt_of {g g' : Glob} (h : OwnedLt g) (hc : g.blocks.size ≤ g'.blocks.size)
    (ho : ∀ b ∈ g'.owned, b ∈ g.owned ∨ b < g'.blocks.size) : OwnedLt g' := fun b hb =>
  (ho b hb).elim (fun h' => Nat.lt_of_lt_of_le (h b h') hc) id

theorem ownedLt_popFrame {mm mm' : Mem} (h : OwnedLt (globOf mm)) (hp : mm.popFrame = .ok mm') :
    OwnedLt (globOf mm') := by
  unfold Mem.popFrame at hp
  cases hf : mm.frames with
  | nil => rw [hf] at hp; cases hp
  | cons fr frs =>
    rw [hf] at hp; cases hp
    refine ownedLt_of h (by simp [globOf, Mem.size_endAll]) fun b hb => .inl ?_
    simp only [Glob.owned, globOf] at hb ⊢
    rw [hf, List.flatMap_cons, List.mem_append]; exact .inr hb

theorem ownedLt_charged {mm : Mem} {n : Nat} (h : OwnedLt (globOf mm)) :
    OwnedLt (globOf (charged mm n)) := h

theorem ownedLt_pushFrameB {mm mm' : Mem} {cfg : SemCfg} {f : Nat} (h : OwnedLt (globOf mm))
    (hp : mm.pushFrameB cfg f = .ok mm') : OwnedLt (globOf mm') := by
  unfold Mem.pushFrameB at hp
  obtain rfl := charge_ok hp
  refine ownedLt_of h (by simp [globOf, Mem.pushFrame]) fun b hb => .inl ?_
  simpa [Glob.owned, globOf, Mem.pushFrame] using hb

theorem ownedLt_alloca {mm mm' : Mem} {size align c : Nat} {d : Bool} {p : Ptr}
    (h : OwnedLt (globOf mm)) (ha : mm.alloca size align d c = .ok (p, mm')) :
    OwnedLt (globOf mm') := by
  obtain ⟨fr, frs, x, hf, -, -, rfl, rfl⟩ := Mem.alloca_eq_ok ha
  refine ownedLt_of h (by simp [globOf]) fun b hb => ?_
  simp only [Glob.owned, globOf, List.flatMap_cons, List.mem_append, List.mem_cons] at hb
  rcases hb with (rfl | hb) | hb
  · exact .inr (by simp [globOf])
  · refine .inl ?_
    simp only [Glob.owned, globOf, hf, List.flatMap_cons, List.mem_append]
    exact .inl hb
  · refine .inl ?_
    simp only [Glob.owned, globOf, hf, List.flatMap_cons, List.mem_append]
    exact .inr hb

theorem ownedLt_charge {mm mm' : Mem} {B : Option Nat} {n : Nat} (h : OwnedLt (globOf mm))
    (hc : mm.charge B n = .ok mm') : OwnedLt (globOf mm') := by
  obtain rfl := charge_ok hc
  exact ownedLt_charged h

theorem ownedLt_stacksave {mm mm' : Mem} {c : Nat} {p : Ptr} (h : OwnedLt (globOf mm))
    (hs : mm.stacksave c = .ok (p, mm')) : OwnedLt (globOf mm') := by
  obtain ⟨x, fr, frs, hf, rfl⟩ := stacksave_ok hs
  refine ownedLt_of h (by simp [globOf]) fun b hb => ?_
  simp only [Glob.owned, globOf, List.flatMap_cons, List.mem_append, List.mem_cons] at hb
  rcases hb with (rfl | hb) | hb
  · exact .inr (by simp [globOf])
  · refine .inl ?_
    simp only [Glob.owned, globOf, hf, List.flatMap_cons, List.mem_append]
    exact .inl hb
  · refine .inl ?_
    simp only [Glob.owned, globOf, hf, List.flatMap_cons, List.mem_append]
    exact .inr hb

theorem ownedLt_stackrestore {mm mm' : Mem} {tok : PPtr} (h : OwnedLt (globOf mm))
    (hs : mm.stackrestore tok = .ok mm') : OwnedLt (globOf mm') := by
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
      refine ownedLt_of h (by simp [globOf, Mem.size_endAll]) fun b hb => .inl ?_
      simp only [Glob.owned, globOf, List.flatMap_cons, List.mem_append] at hb
      simp only [Glob.owned, globOf, hf, List.flatMap_cons, List.mem_append]
      exact hb.imp_left (hsub b)

/-- A `tail` call's hide and reveal set flags only. -/
theorem ownedLt_hideFrame {fn : Func} {ρ : Env} {hd : Bool} :
    KT (fun s => OwnedLt (globOf s.mem)) (hideFrame fn ρ hd)
      (fun _ s => OwnedLt (globOf s.mem)) :=
  KT.intro fun s₀ hs₀ => (hideFrame_mem fn ρ hd s₀).conseq (fun _ h => h) fun _ s ⟨L, hs⟩ => by
    rw [hs]
    have hkm := callKept_setNoModRef
      (hideAll (byvalBlks fn ρ) hd (hideAll (topBlks s₀.mem) hd s₀.mem)) L hd
    refine ownedLt_of hs₀ ((grel_hideAll _ _ _ |>.trans (grel_hideAll _ _ _)).trans hkm.grel).count
      fun b hb => .inl ?_
    simpa only [Glob.owned, hkm.frames, frames_hideAll] using hb


/-! ## The primitives

A step that keeps `CallKept` keeps `OwnedLt` (`OwnedLt.callKept`), so each obligation is
`kt_step` with `ownedLt_ext` plus the leaves above. -/

/-- `OwnedLt` of the current state is extended by `CallKept`: the side condition of
`Keeps.kt_bind`. -/
theorem ownedLt_ext (s₀ s : St) (h : OwnedLt (globOf s₀.mem))
    (hk : CallKept (globOf s₀.mem) (globOf s.mem)) : OwnedLt (globOf s.mem) :=
  h.callKept hk

/-- A computation that keeps `CallKept` keeps `OwnedLt`. -/
theorem Keeps.ownedLt {α : Type} {x : M α} (hx : Keeps x) :
    KT (fun s => OwnedLt (globOf s.mem)) x (fun _ s => OwnedLt (globOf s.mem)) :=
  hx.kt fun _ _ _ h hk => h.callKept hk

/-- One step of an `OwnedLt` proof of a `do` block (`kt_step` with `ownedLt_ext`). -/
macro "ow_step" : tactic => `(tactic| kt_step ownedLt_ext)

/-- **Leaving a function** (`popFrame`) keeps `OwnedLt`. -/
theorem ownedLt_popFrameM :
    KT (fun s => OwnedLt (globOf s.mem)) IR.popFrame (fun _ s => OwnedLt (globOf s.mem)) := by
  rw [popFrame_mem]
  exact KT.bind (R := fun _ s => OwnedLt (globOf s.mem))
    (KT.memWrite fun _ h _ hm => ownedLt_popFrame h hm) fun _ => KT.modify fun _ h => h

/-- An `alloca` keeps `OwnedLt` (`ownedLt_alloca`). -/
theorem ownedLt_allocaReq (size align : Nat) (sd : Bool) (c : Nat) :
    KT (fun s => OwnedLt (globOf s.mem)) (liftMem fun x => x.alloca size align sd c)
      (fun _ s => OwnedLt (globOf s.mem)) :=
  KT.liftMem fun _ h _ _ hm => ownedLt_alloca h hm

/-- A store keeps `OwnedLt` (`callKept_storeVia`). -/
theorem ownedLt_storeReq (sp : AccSpace) (t : Ty) (p : PPtr) (v : Val) (a : Nat) :
    KT (fun s => OwnedLt (globOf s.mem)) (memWrite fun x => x.storeVia sp t p v a)
      (fun _ s => OwnedLt (globOf s.mem)) :=
  KT.memWrite fun _ h _ hm => h.callKept (callKept_storeVia hm)

/-- A state update outside the memory keeps `OwnedLt`. -/
theorem ownedLt_modify (f : St → St) (hf : ∀ s, (f s).mem = s.mem) :
    KT (fun s => OwnedLt (globOf s.mem)) (modify f : M Unit) (fun _ s => OwnedLt (globOf s.mem)) :=
  KT.modify fun s h => by rw [hf s]; exact h

/-- **A variadic definition's areas keep `OwnedLt`** (`vaBuild`): two `alloca`s, the activation's
record. -/
theorem ownedLt_vaBuild (pr : VaPrep) :
    KT (fun s => OwnedLt (globOf s.mem)) (vaBuild pr : M VaRec)
      (fun _ s => OwnedLt (globOf s.mem)) := by
  unfold vaBuild
  simp only [access_mem, memAccess_alloca]
  repeat' (first
    | with_reducible exact KT.pure _ fun _ h => h
    | ((with_reducible refine KT.modify ?_) <;> (intro _ h; exact h))
    | ((with_reducible refine (ownedLt_modify _ ?_).bind fun _ => ?_) <;> try (intro _; rfl))
    | with_reducible refine Keeps.chooseInt.kt_bind ownedLt_ext fun _ => ?_
    | with_reducible refine (ownedLt_allocaReq _ _ _ _).bind fun _ => ?_
    | split
    | dsimp only)

/-- **The activation's areas** (`vaAreas`) keep `OwnedLt`. -/
theorem ownedLt_vaAreas :
    KT (fun s => OwnedLt (globOf s.mem)) (vaAreas : M (VaRec × Option VaPrep))
      (fun _ s => OwnedLt (globOf s.mem)) := by
  unfold vaAreas
  repeat' (first
    | with_reducible exact KT.pure _ fun _ h => h
    | with_reducible refine (ownedLt_vaBuild _).bind fun _ => ?_
    | with_reducible exact KT.unsupported _
    | with_reducible refine Keeps.get.kt_bind ownedLt_ext fun _ => ?_
    | split
    | dsimp only)

/-- **`va_start` keeps `OwnedLt`**: its checks keep `CallKept`, its first run makes the areas
(`ownedLt_vaAreas`), then the tag's store. -/
theorem ownedLt_vaStartExec (p : Val) :
    KT (fun s => OwnedLt (globOf s.mem)) (vaStartExec p : M Unit)
      (fun _ s => OwnedLt (globOf s.mem)) := by
  unfold vaStartExec
  simp only [access_mem, memAccess_store]
  repeat' (first
    | with_reducible exact KT.pure _ fun _ h => h
    | ((with_reducible refine KT.modify ?_) <;> (intro _ h; exact h))
    | with_reducible exact KT.ub_bind _
    | with_reducible exact KT.ub _
    | with_reducible refine keeps_asPtr.kt_bind ownedLt_ext fun _ => ?_
    | with_reducible refine Keeps.get.kt_bind ownedLt_ext fun _ => ?_
    | with_reducible refine keeps_checkEffect.discard.kt_bind ownedLt_ext fun _ => ?_
    | with_reducible refine keeps_checkR.kt_bind ownedLt_ext fun _ => ?_
    | with_reducible refine ownedLt_vaAreas.bind fun _ => ?_
    | with_reducible refine (ownedLt_storeReq _ _ _ _ _).bind fun _ => ?_
    | with_reducible refine keeps_vaFill.kt_bind ownedLt_ext fun _ => ?_
    | with_reducible exact keeps_vaFill.ownedLt
    | split
    | dsimp only)

/-- **An intrinsic keeps `OwnedLt`**: `stacksave`, `stackrestore` and `va_start` move the innermost
frame (`ownedLt_stacksave`, `ownedLt_stackrestore`, `ownedLt_vaStartExec`), every other intrinsic
keeps `CallKept` (`keeps_intrinsicExec`). -/
theorem ownedLt_intrinsic (i : Intrinsic) (args : List Val) (fty : FnTy) (cfg : SemCfg) :
    KT (fun s => OwnedLt (globOf s.mem)) (Intrinsic.exec i args fty cfg)
      (fun _ s => OwnedLt (globOf s.mem)) := by
  by_cases h₃ : i = .vaStart
  · subst h₃
    rcases args with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> delta Intrinsic.exec <;> dsimp only
    · exact (Keeps.throwIllFormed _).ownedLt
    · exact (ownedLt_vaStartExec a).bind fun _ => KT.pure _ fun _ h => h
    · exact (Keeps.throwIllFormed _).ownedLt
  by_cases h₁ : i = .stacksave
  · subst h₁
    rcases args with _ | ⟨a, rest⟩ <;> delta Intrinsic.exec <;> dsimp only
    · exact Keeps.chooseInt.kt_bind ownedLt_ext fun c =>
        (KT.liftMem fun _ hs _ _ hm => ownedLt_stacksave hs hm).bind fun _ =>
          KT.pure _ fun _ h => h
    · exact (Keeps.throwIllFormed _).ownedLt
  by_cases h₂ : i = .stackrestore
  · subst h₂
    rcases args with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> delta Intrinsic.exec <;> dsimp only
    · exact (Keeps.throwIllFormed _).ownedLt
    · exact keeps_asPtr.kt_bind ownedLt_ext fun q =>
        (KT.memWrite fun _ hs _ hm => ownedLt_stackrestore hs hm).bind fun _ =>
          KT.pure _ fun _ h => h
    · exact (Keeps.throwIllFormed _).ownedLt
  exact (keeps_intrinsicExec h₁ h₂ h₃).ownedLt

/-- **`allocaStep`** keeps `OwnedLt`: the charge moves counters only, the new block is the next
id. -/
theorem ownedLt_allocaStep (cfg : SemCfg) (ρ : Env) (static sd : Bool) (t : Ty) (cw : Nat)
    (count : Opd) (align : Nat) :
    KT (fun s => OwnedLt (globOf s.mem)) (allocaStep cfg ρ static sd t cw count align)
      (fun _ s => OwnedLt (globOf s.mem)) := by
  unfold allocaStep
  simp only [stackWrite_charge]
  refine keeps_opdEval.kt_bind ownedLt_ext fun _ => ?_
  refine keeps_asInt.kt_bind ownedLt_ext fun _ => ?_
  refine keeps_getDefined.kt_bind ownedLt_ext fun _ => ?_
  repeat' (first
    | exact KT.bind (R := fun _ s => OwnedLt (globOf s.mem))
        (KT.memWrite fun _ h _ hm => ownedLt_charge h hm) fun _ =>
        KT.bind (R := fun _ s => OwnedLt (globOf s.mem))
          (KT.liftMem fun _ h _ _ hm => ownedLt_alloca h hm) fun _ => KT.pure _ fun _ h => h
    | ow_step)

/-- **A call's arguments** keep `OwnedLt`: the checks and the copies keep `CallKept`, the copies'
charge moves counters only. -/
theorem ownedLt_evalCallArgs {cfg : SemCfg} {n : Nat} {ρ : Env} {ps : List ParamAttrs} {i : Nat}
    {as : List Arg} {pend : Option String} :
    KT (fun s => OwnedLt (globOf s.mem)) (evalCallArgs cfg n ρ ps i as pend)
      (fun _ s => OwnedLt (globOf s.mem)) := by
  unfold evalCallArgs
  refine (keeps_checkCallArgs i as).kt_bind ownedLt_ext fun _ => ?_
  refine (keeps_checkStoreBacks _).kt_bind ownedLt_ext fun _ => ?_
  refine (keeps_raiseRefused _).kt_bind ownedLt_ext fun _ => ?_
  refine (KT.chargeCopies (Q' := fun _ s => OwnedLt (globOf s.mem)) (fun _ _ h => h)
    fun _ h _ hm => ownedLt_charge h hm).bind fun _ => ?_
  exact (keeps_makeCopies _ _).ownedLt

/-- A `tail` `va_start`'s tag check (`vaTailTag`): a hide, a check, a reveal. -/
theorem ownedLt_vaTailTag (fn : Func) (ρ : Env) (tl : Bool) (i : Intrinsic) (args : List Val) :
    KT (fun s => OwnedLt (globOf s.mem)) (vaTailTag fn ρ tl i args : M Unit)
      (fun _ s => OwnedLt (globOf s.mem)) := by
  unfold vaTailTag
  repeat' (first
    | with_reducible exact KT.pure _ fun _ h => h
    | with_reducible exact ownedLt_hideFrame
    | with_reducible refine ownedLt_hideFrame.bind fun _ => ?_
    | with_reducible refine keeps_checkR.kt_bind ownedLt_ext fun _ => ?_
    | split)

/-- **`beginCall`** keeps `OwnedLt`: an intrinsic, with the hide and reveal of a `tail` memory
intrinsic around it, and the checks and copies of the arguments. -/
theorem ownedLt_beginCall (cfg : SemCfg) (m : Module) (fn : Func) (ρ : Env) (c : Call) :
    KT (fun s => OwnedLt (globOf s.mem)) (beginCall cfg m fn ρ c)
      (fun _ s => OwnedLt (globOf s.mem)) := by
  unfold beginCall
  repeat' (first
    | with_reducible exact KT.pure _ fun _ h => h
    | with_reducible refine ownedLt_evalCallArgs.bind fun _ => ?_
    | with_reducible refine (ownedLt_vaTailTag _ _ _ _ _).bind fun _ => ?_
    | with_reducible refine (keeps_checkCallArgs _ _).kt_bind ownedLt_ext fun _ => ?_
    | with_reducible refine (keeps_checkStoreBacks _).kt_bind ownedLt_ext fun _ => ?_
    | with_reducible refine ownedLt_hideFrame.bind fun _ => ?_
    | with_reducible refine (ownedLt_intrinsic _ _ _ _).bind fun _ => ?_
    | with_reducible exact KT.unsupported_bind _
    | rw [bind_assoc]
    | ow_step)

/-- The check of a result against the activation's `captures` (`StG.retCaptured`, in `leave`)
keeps every state predicate: it reads the state, then is UB or nothing. -/
theorem KT.retCapturedM {P : St → Prop} (c : Bool) (v : Val) :
    KT P ((if c then (do
      if StG.retCaptured (← (MonadState.get : M St)) v then IR.ub retCapturedWhy)
      else Pure.pure () : M Unit)) (fun _ s => P s) := by
  split
  · refine KT.get.bind fun _ => ?_
    split
    · exact KT.ub _
    · exact KT.pure _ fun _ h => h.2
  · exact KT.pure _ fun _ h => h

/-- **`leave`** keeps `OwnedLt`: the parameters' ends keep `CallKept`, the `captures` check of
the result reads the state, then the pop. -/
theorem ownedLt_leave (fn : Func) (ρ : Env) (r : Ret) :
    KT (fun s => OwnedLt (globOf s.mem)) (leave fn ρ r) (fun _ s => OwnedLt (globOf s.mem)) := by
  cases r with
  | unwind e =>
    unfold leave
    dsimp only
    repeat' (first
      | exact ownedLt_popFrameM.bind fun _ => KT.pure _ fun _ h => h
      | ow_step)
  | ret v =>
    unfold leave
    dsimp only
    refine keeps_vaExit.kt_bind ownedLt_ext fun _ => ?_
    split
    · exact KT.ub_bind _
    refine (keeps_exitParams _ _).kt_bind ownedLt_ext fun _ => ?_
    refine (KT.retCapturedM _ _).bind fun _ => ?_
    refine ownedLt_popFrameM.bind fun _ =>
      KT.bind (R := fun _ s => OwnedLt (globOf s.mem)) ?_ fun _ => KT.pure _ fun _ h => h
    split
    · refine KT.get.bind fun _ => ?_
      split
      · exact KT.unsupported _
      · exact KT.pure _ fun _ h => h.2
    · exact KT.pure _ fun _ h => h

/-- **One step of a defined function's frame keeps `OwnedLt`.** -/
theorem ownedLt_fnStep (cfg : SemCfg) (m : Module) (fr : FnFrame) :
    KT (fun s => OwnedLt (globOf s.mem)) (fnStep cfg m fr) (fun _ s => OwnedLt (globOf s.mem)) := by
  unfold IR.fnStep
  repeat' (first
    | with_reducible exact KT.pure _ fun _ h => h
    | with_reducible exact ownedLt_leave _ _ _
    | with_reducible refine ownedLt_hideFrame.bind fun _ => ?_
    | with_reducible refine (ownedLt_beginCall _ _ _ _ _).bind fun _ => ?_
    | with_reducible refine (ownedLt_allocaStep _ _ _ _ _ _ _ _).bind fun _ => ?_
    | with_reducible refine keeps_checkResume.kt_bind ownedLt_ext fun _ => ?_
    | with_reducible refine (checkInstEffect_keeps _ _).kt_bind ownedLt_ext fun _ => ?_
    | with_reducible refine (inst_exec_keeps _ _ _ _ _ _).kt_bind ownedLt_ext fun _ => ?_
    | ow_step)

/-- **`fnResume` keeps `OwnedLt`**, on every path: a `tail` call's reveal, a returned call's
result, the unwound call's arguments, and unwinding past the frame (`exitParams`, then the pop). -/
theorem ownedLt_fnResume (m : Module) (fr : FnFrame) (r : Ret) :
    KT (fun s => OwnedLt (globOf s.mem)) (fnResume m fr r) (fun _ s => OwnedLt (globOf s.mem)) := by
  unfold fnResume
  refine (KT.releaseCopies (Q' := fun _ s => OwnedLt (globOf s.mem)) (fun _ _ h => h)
    fun _ h => h).bind fun _ => ?_
  repeat' (first
    | with_reducible exact KT.pure _ fun _ h => h
    | with_reducible refine ownedLt_hideFrame.bind fun _ => ?_
    | with_reducible refine ownedLt_popFrameM.bind fun _ => ?_
    | with_reducible refine keeps_padFor.kt_bind ownedLt_ext fun _ => ?_
    | with_reducible refine (keeps_unwindArgs _ _).kt_bind ownedLt_ext fun _ => ?_
    | with_reducible refine (keeps_unwindCopies _ _).kt_bind ownedLt_ext fun _ => ?_
    | ow_step)

/-- **`envResume` keeps `OwnedLt`**: it writes `escaped` flags and state outside the memory
(`envResume_kept`'s steps). -/
theorem ownedLt_envResume (e : EnvFrame) (r : Ret) :
    KT (fun s => OwnedLt (globOf s.mem)) (EnvFrame.resume e r)
      (fun _ s => OwnedLt (globOf s.mem)) := by
  unfold EnvFrame.resume; simp only [wholeMem_mem]
  cases r with
  | ret v =>
    dsimp only
    split
    · refine Keeps.kt_bind (Keeps.modify ?_) ownedLt_ext fun _ => KT.pure _ fun _ h => h
      intro; rfl
    · exact KT.pure _ fun _ h => h
    · refine (KT.get (P := fun s => OwnedLt (globOf s.mem))).bind fun s₁ => ?_
      refine KT.conseq (P := fun s => OwnedLt (globOf s.mem)) ?_ (fun _ h => h.2)
        (fun _ _ h => h)
      split
      · exact KT.unsupported_bind _
      · simp only [pure_bind]
        refine Keeps.kt_bind (Keeps.modify ?_) ownedLt_ext fun _ => ?_
        · intro; rfl
        refine Keeps.kt_bind (Keeps.modify ?_) ownedLt_ext fun _ => ?_
        · intro; rfl
        refine Keeps.kt_bind (Keeps.memWrite ?_) ownedLt_ext fun _ => KT.pure _ fun _ h => h
        intro mm mm' h
        cases h; exact callKept_escapeVal mm v
  | unwind _ =>
    dsimp only
    split
    · exact Keeps.kt_bind (Keeps.emit _) ownedLt_ext fun _ => KT.throw _
    · exact KT.throw _

/-- **The environment step keeps `OwnedLt`**: it keeps `CallKept` (`keepsR_envStep`), callbacks,
the built-ins and exit processing included. -/
theorem ownedLt_envStep (cfg : SemCfg) (m : Module) (e : EnvFrame) :
    KT (fun s => OwnedLt (globOf s.mem)) (envStep cfg m e) (fun _ s => OwnedLt (globOf s.mem)) :=
  (keepsR_envStep cfg m e).kt fun _ _ _ h _ hk => h.callKept hk

/-- **Entering a defined function keeps `OwnedLt`**: `initFn_kept`'s steps, with the push of an
empty frame (`ownedLt_pushFrameB`). -/
theorem ownedLt_initFn (cfg : SemCfg) (m : Module) (f : FnId) (args : List Val) (site : FnAttrs) :
    KT (fun s => OwnedLt (globOf s.mem)) (initFn cfg m f args site)
      (fun _ s => OwnedLt (globOf s.mem)) := by
  unfold initFn
  dsimp only
  refine (keeps_func? m f).kt_bind ownedLt_ext fun fn => ?_
  split
  · refine (Keeps.mapM_list fun _ _ => keeps_checkAttrs _ _ _).kt_bind ownedLt_ext fun _ => ?_
    refine (keeps_enterActive m f).kt_bind ownedLt_ext fun _ => ?_
    refine (keeps_pushAct _).kt_bind ownedLt_ext fun _ => ?_
    refine (keeps_bindRoots _ _ _ _).kt_bind ownedLt_ext fun _ => ?_
    refine KT.bind (R := fun _ s => OwnedLt (globOf s.mem)) ?_ fun _ => KT.pure _ fun _ h => h
    exact KT.memWrite fun s h mm hm => ownedLt_pushFrameB h hm
  · exact KT.throw_bind _

/-- **Entering a variadic definition keeps `OwnedLt`** (`vaInit`): the note taken, the layout
prepared, `ownedLt_initFn`, then the layout recorded. -/
theorem ownedLt_vaInit (cfg : SemCfg) (m : Module) (f : FnId) (args : List Val) (site : FnAttrs) :
    KT (fun s => OwnedLt (globOf s.mem)) (vaInit cfg m f args site)
      (fun _ s => OwnedLt (globOf s.mem)) := by
  unfold vaInit
  refine (keeps_func? m f).kt_bind ownedLt_ext fun fn => ?_
  refine keeps_vaTakeCall.kt_bind ownedLt_ext fun x => ?_
  split
  all_goals first
    | refine keeps_vaPrep.kt_bind ownedLt_ext fun _ => ?_
    | simp only [pure_bind]
  all_goals
    refine (ownedLt_initFn cfg m f _ site).bind fun _ => ?_
    exact KT.bind (KT.modify fun _ h => h) fun _ => KT.pure _ fun _ h => h

/-- **`init` keeps `OwnedLt`**: a defined function's entry (`ownedLt_initFn`, `ownedLt_vaInit`), or
an environment frame, which pushes no memory frame. -/
theorem ownedLt_init (cfg : SemCfg) (m : Module) (c : CallTarget) :
    KT (fun s => OwnedLt (globOf s.mem)) (IR.init cfg m c) (fun _ s => OwnedLt (globOf s.mem)) := by
  unfold IR.init
  split
  · dsimp only
    refine (keeps_func? m _).kt_bind ownedLt_ext fun _ => ?_
    split
    · exact KT.throw_bind _
    · refine (keeps_func? m _).kt_bind ownedLt_ext fun _ => ?_
      split
      · exact (ownedLt_vaInit cfg m _ _ _).bind fun _ => KT.pure _ fun _ h => h
      · exact (ownedLt_initFn cfg m _ _ _).bind fun _ => KT.pure _ fun _ h => h
  · exact (keeps_decl? m _).kt_bind ownedLt_ext fun _ => KT.pure _ fun _ h => h
  · exact KT.throw _

/-! ## Module initialisation -/

theorem keeps_allocCode (n : Nat) (u : Nat → Bool) : Keeps (IR.allocCode n u) := by
  unfold IR.allocCode
  dsimp only
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  repeat' (first
    | keeps_struct
    | with_reducible exact Keeps.chooseInt
    | (with_reducible refine Keeps.liftMem fun _ _ _ h => ?_
       exact callKept_alloc h)
    | ck_keeps_leaf)

/-- **Module initialisation keeps `CallKept`**: it allocates blocks no frame owns and writes the
initialisers' bytes and the declarations' environment bytes. -/
theorem keeps_initModule (m : Module) : Keeps (IR.initModule m) := by
  unfold IR.initModule
  dsimp only
  rw [← Array.forIn_toList]
  repeat' (first
    | keeps_struct
    | with_reducible exact Keeps.chooseInt
    | with_reducible exact keeps_allocCode _ _
    | with_reducible exact keeps_constEval _
    | with_reducible exact keeps_chooseEnvs _
    | (with_reducible refine Keeps.liftMem fun _ _ _ h => ?_
       exact callKept_alloc h)
    | (with_reducible refine Keeps.memWrite fun _ _ h => ?_
       exact callKept_initGlobal h)
    | ck_keeps_leaf)

/-- The empty memory has no frame. -/
theorem ownedLt_empty : OwnedLt (globOf Mem.empty) := fun b hb => by
  simp [Glob.owned, globOf, Mem.empty] at hb

/-! ## The run invariant -/

/-- A frame step's postcondition in `ownedInv`, from `OwnedLt` after the step. -/
theorem stepPost_ownedLt (x : StepRes) (o : Orc) (s : St) (h : List Event)
    (hx : OwnedLt (globOf s.mem)) :
    stepPost (fun (_ : CallFrame) (_ : Orc) s (_ : List Event) => OwnedLt (globOf s.mem))
      (fun (_ : Ret) (_ : Orc) s (_ : List Event) => OwnedLt (globOf s.mem))
      (fun (_ : CallFrame) (_ : CallTarget) => ⌜True⌝ ⊓ fun (_ : Orc) s (_ : List Event) =>
        OwnedLt (globOf s.mem)) x o s h := by
  match x with
  | .inl _ => exact hx
  | .inr (.inl _) => exact hx
  | .inr (.inr (_, _)) =>
    simp only [stepPost_call, meet_apply, meet_prop_eq_and, CompleteLattice.ofProp_apply,
      ofProp_prop_eq]
    exact ⟨trivial, hx⟩

/-- **`OwnedLt` is a frame invariant** of `sem cfg m`, every outcome allowed: no ghost, the same
assertion on calls, results and frames, no fact on a suspended frame. -/
def ownedInv [Who] (cfg : SemCfg) (m : Module) : FrameInv Sound.DivOK Unit (sem cfg m) anyErr where
  pre _ _ _ s _ := OwnedLt (globOf s.mem)
  post _ _ _ _ s _ := OwnedLt (globOf s.mem)
  frame _ _ _ _ s _ := OwnedLt (globOf s.mem)
  susp _ _ _ _ := True
  callee _ _ _ _ := ()
  init _ c := ownedLt_init cfg m c
  fstep _ _ fr := by
    match fr with
    | .fn fr => exact ⟨fun o s hh hs => Triple.entails_wp_of_post (ownedLt_fnStep cfg m fr)
            (fun x o s h hx => stepPost_ownedLt x o s h hx) o s hh hs⟩
    | .env e => exact ⟨fun o s hh hs => Triple.entails_wp_of_post (ownedLt_envStep cfg m e)
            (fun x o s h hx => stepPost_ownedLt x o s h hx) o s hh hs⟩
  resume _ _ fr _ r _ := by
    match fr with
    | .fn fr => exact ⟨fun o s hh h => Triple.entails_wp_of_post (ownedLt_fnResume m fr r)
            (fun x _ _ _ hx => by cases x <;> exact hx) o s hh h⟩
    | .env e => exact ⟨fun o s hh h => Triple.entails_wp_of_post (ownedLt_envResume e r)
            (fun x _ _ _ hx => by cases x <;> exact hx) o s hh h⟩
  divPre _ _ := divOK_anyErr _
  divFrame _ _ _ := divOK_anyErr _

end LLVM2Lean.IR.CallKept

namespace LLVM2Lean.IR

open LLVM2Lean FVM MemInst CallKept

variable {w : Who}

/-! ## Every call, every machine step -/

/-- **A whole call keeps `OwnedLt`**: every call of every module started where
every frame-owned block exists ends, if it returns or unwinds to its caller, in such a state. -/
theorem Module.call_ownedLt (cfg : SemCfg) (m : Module) (c : CallTarget) :
    KT (fun s => OwnedLt (globOf s.mem)) (Module.call cfg m c)
      (fun _ s => OwnedLt (globOf s.mem)) :=
  (ownedInv cfg m).callBig () c

/-- A suspended frame resumed, then its activation run to its end, keeps `OwnedLt`
(`FrameInv.contBig`). -/
theorem contBig_ownedLt (cfg : SemCfg) (m : Module) (fr : CallFrame) (r : Ret) :
    KT (fun s => OwnedLt (globOf s.mem)) (contBig (sem cfg m) fr r)
      (fun _ s => OwnedLt (globOf s.mem)) :=
  (ownedInv cfg m).contBig (fun _ _ s _ => OwnedLt (globOf s.mem))
    (fun _ _ s _ => OwnedLt (globOf s.mem)) (fun _ _ => True) (fun _ _ => ())
    (fun _ => divOK_anyErr _) (fun fr => (ownedInv cfg m).fstep () default fr)
    (fun fr c' r h => (ownedInv cfg m).resume () default fr c' r h)
    ((ownedInv cfg m).resume () default fr default r trivial)

/-- The big-step meaning of a stack of suspended frames keeps `OwnedLt`. -/
theorem resumeBig_ownedLt (cfg : SemCfg) (m : Module) :
    ∀ (st : List CallFrame) (r : Ret), KT (fun s => OwnedLt (globOf s.mem))
      (resumeBig (sem cfg m) st r) (fun _ s => OwnedLt (globOf s.mem))
  | [], r => KT.pure r fun _ h => h
  | fr :: st, r => by
    rw [resumeBig_cons]
    exact (contBig_ownedLt cfg m fr r).bind fun r' => resumeBig_ownedLt cfg m st r'

/-- **The machine keeps `OwnedLt`** from a call above any stack of suspended frames
(`FrameInv.runM_call`). -/
theorem runM_call_ownedLt (cfg : SemCfg) (m : Module) (c : CallTarget) (st : List CallFrame) :
    KT (fun s => OwnedLt (globOf s.mem)) (runM (sem cfg m) (.call c st))
      (fun _ s => OwnedLt (globOf s.mem)) :=
  (ownedInv cfg m).runM_call () c st fun r => resumeBig_ownedLt cfg m st r

/-- **The machine keeps `OwnedLt`** from every configuration: a call, a running frame (its
activation by `FrameInv.iter_bigStep`) or a result, above any stack. -/
theorem runM_ownedLt (cfg : SemCfg) (m : Module) :
    ∀ ms : MState CallTarget CallFrame Ret, KT (fun s => OwnedLt (globOf s.mem))
      (runM (sem cfg m) ms) (fun _ s => OwnedLt (globOf s.mem))
  | .call c st => runM_call_ownedLt cfg m c st
  | .exec fr st => by
    rw [runM_exec, resumeM_eq_resumeBig]
    have hi : KT (fun s => OwnedLt (globOf s.mem))
        (iter (bigStep (sem cfg m) (callBig (sem cfg m))) fr)
        (fun _ s => OwnedLt (globOf s.mem)) :=
      (ownedInv cfg m).iter_bigStep (ownedInv cfg m).callBig () default fr
    exact hi.bind fun r => resumeBig_ownedLt cfg m st r
  | .ret r st => by
    rw [show runM (sem cfg m) (.ret r st) = resumeM (sem cfg m) st r from rfl,
      resumeM_eq_resumeBig]
    exact resumeBig_ownedLt cfg m st r

/-- **Every machine step keeps `OwnedLt`**: `init`, a frame step, a resumption. -/
theorem mstep_ownedLt (cfg : SemCfg) (m : Module) :
    ∀ ms : MState CallTarget CallFrame Ret, KT (fun s => OwnedLt (globOf s.mem))
      (mstep (sem cfg m) ms) (fun _ s => OwnedLt (globOf s.mem))
  | .call c _ => KT.map_same (ownedLt_init cfg m c)
  | .exec (.fn fr) _ => KT.map_same (ownedLt_fnStep cfg m fr)
  | .exec (.env e) _ => KT.map_same (ownedLt_envStep cfg m e)
  | .ret _ [] => KT.pure _ fun _ h => h
  | .ret r (.fn fr :: _) => KT.map_same (ownedLt_fnResume m fr r)
  | .ret r (.env e :: _) => KT.map_same (ownedLt_envResume e r)

/-- **`OwnedLt` at every configuration a run reaches**: along the machine's configuration step at
fixed oracles (`machineT`, the step of the executable driver `Exec.run`), from a configuration
whose state satisfies `OwnedLt`, every configuration reached does. -/
theorem machine_reach_ownedLt (cfg : SemCfg) (m : Module) (o : Orc) {x y : MCfg}
    {t : List Event} (h : TStep.Star (toTStep (machineT cfg m o)) x t y)
    (hx : OwnedLt (globOf x.2.mem)) : OwnedLt (globOf y.2.mem) := by
  induction h with
  | refl => exact hx
  | next x x' x'' es t hst _ ih =>
    apply ih
    obtain ⟨ms, s⟩ := x
    have hk := (mstep_ownedLt (w := Who.main) cfg m ms).run (o := o) (s := s) hx
    simp only [toTStep, machineT, SemM.cstep] at hst
    cases hr : (mstep (haveI : Who := Who.main; sem cfg m) ms).run o s with
    | ret l p =>
      rw [hr] at hst hk
      obtain ⟨res, s'⟩ := p
      rw [T.map_ret] at hst
      cases res with
      | ok a =>
        cases a with
        | inl ms' =>
          simp only [route, Prod.mk.injEq, Sum.inl.injEq] at hst
          obtain ⟨-, rfl⟩ := hst
          exact hk
        | inr r => simp [route] at hst
      | error e => simp [route] at hst
    | div d =>
      rw [hr, map_eq_pure_bind, T.div_bind] at hst
      simp only [Prod.mk.injEq, Sum.inl.injEq] at hst
      obtain ⟨-, rfl⟩ := hst
      exact hx

/-! ## The reference run -/

/-- **The whole-program run keeps `OwnedLt`**: module initialisation (`keeps_initModule`), then
the machine above the start frame (`runM_call_ownedLt`). -/
theorem Module.run_ownedLt (cfg : SemCfg) (m : Module) (f : FnId) (args : List Val) :
    KT (fun s => OwnedLt (globOf s.mem)) (IR.run cfg m f args)
      (fun _ s => OwnedLt (globOf s.mem)) := by
  unfold IR.run
  refine (keeps_initModule m).ownedLt.bind fun _ => ?_
  refine (runM_call_ownedLt cfg m _ rootStack).bind fun r => ?_
  cases r with
  | ret v => exact KT.pure _ fun _ h => h
  | unwind _ => exact KT.throw _

/-- The setup of the reference run, module initialisation (`Exec.callSetup`), keeps `OwnedLt`. -/
theorem callSetup_ownedLt (m : Module) (f : FnId) (args : List Val) :
    KT (fun s => OwnedLt (globOf s.mem)) (Exec.callSetup m f args)
      (fun _ s => OwnedLt (globOf s.mem)) := by
  unfold Exec.callSetup
  exact (keeps_initModule m).ownedLt.bind fun _ => KT.pure _ fun _ h => h

/-- **The reference run starts in `OwnedLt` and stays in it**: the state in which the setup of
`runAt` (module initialisation from the empty memory, `Exec.callSetup`) hands the entry call to the
machine satisfies `OwnedLt`, and so does every configuration the machine reaches from there (the
configurations of the executable driver `Exec.run`). -/
theorem runAt_reach_ownedLt (cfg : SemCfg) (m : Module) (f : FnId) (args : List Val) (o : Orc)
    {l : List Event} {c : CallTarget} {s : St}
    (hs : (Exec.callSetup m f args).run o St.init = .ret l (.ok c, s)) {t : List Event} {y : MCfg}
    (h : TStep.Star (toTStep (machineT cfg m o)) (.call c rootStack, s) t y) :
    OwnedLt (globOf y.2.mem) := by
  have hk := (callSetup_ownedLt m f args).run (o := o) (s := St.init) ownedLt_empty
  rw [hs] at hk
  exact machine_reach_ownedLt cfg m o h hk

/-- The final state of the reference run `runAt` satisfies `OwnedLt`. -/
theorem runAt_ownedLt (cfg : SemCfg) (m : Module) (f : FnId) (args : List Val) (o : Orc)
    {l : List Event} {r : Ret} {s : St} (h : runAt cfg m f args o = .ret l (.ok r, s)) :
    OwnedLt (globOf s.mem) := by
  have hk := (Module.run_ownedLt cfg m f args).run (o := o) (s := St.init) ownedLt_empty
  rw [show (IR.run cfg m f args).run o St.init = runAt cfg m f args o from rfl, h] at hk
  exact hk

/-! ## `freeCopy` at every call instruction of a run -/

/-- **`freeCopy`'s guard at every call instruction of a machine run**: in a
run of the machine from a configuration in `OwnedLt`, at every configuration it reaches that runs
a defined function's frame, if the step suspends the frame on a call and the callee's run
(`Module.call`, which is what the machine runs, `runM_call`) returns, `fnResume` runs as its layer
view `fnResumeL`: every `byval` argument's end is `memOp stL id (Op.freeCopy x)`. -/
theorem machine_callInst_freeCopy (cfg : SemCfg) (m : Module) (o : Orc) {x : MCfg}
    {t : List Event} {fr : FnFrame} {st : List CallFrame} {s₀ s₁ s₂ : St}
    {l₁ l₂ : List Event}
    {tgt : CallTarget} {fr' : FnFrame} {r : Ret} (hx : OwnedLt (globOf x.2.mem))
    (h : TStep.Star (toTStep (machineT cfg m o)) x t (.exec (.fn fr) st, s₀))
    (h₁ : (fnStep cfg m fr).run o s₀ = .ret l₁ (.ok (.inr (.inr (tgt, .fn fr'))), s₁))
    (h₂ : (Module.call cfg m tgt).run o s₁ = .ret l₂ (.ok r, s₂)) :
    (fnResume m fr' r).run o s₂ = (fnResumeL m fr' r).run o s₂ :=
  callInst_freeCopy cfg m fr (machine_reach_ownedLt cfg m o h hx) h₁ h₂

/-- **`freeCopy`'s guard at every call instruction of the reference run**: in `runAt`'s run (module
initialisation from the empty memory, then the machine above the start frame), every call
instruction's `byval` arguments end as `memOp stL id (Op.freeCopy x)`
(`machine_callInst_freeCopy` from `runAt_reach_ownedLt`'s start). No hypothesis on the module. -/
theorem runAt_callInst_freeCopy (cfg : SemCfg) (m : Module) (f : FnId) (args : List Val)
    (o : Orc) {l : List Event} {c : CallTarget} {s : St}
    (hs : (Exec.callSetup m f args).run o St.init = .ret l (.ok c, s)) {t : List Event}
    {fr : FnFrame}
    {st : List CallFrame} {s₀ s₁ s₂ : St} {l₁ l₂ : List Event} {tgt : CallTarget}
    {fr' : FnFrame} {r : Ret}
    (h : TStep.Star (toTStep (machineT cfg m o)) (.call c rootStack, s) t (.exec (.fn fr) st, s₀))
    (h₁ : (fnStep cfg m fr).run o s₀ = .ret l₁ (.ok (.inr (.inr (tgt, .fn fr'))), s₁))
    (h₂ : (Module.call cfg m tgt).run o s₁ = .ret l₂ (.ok r, s₂)) :
    (fnResume m fr' r).run o s₂ = (fnResumeL m fr' r).run o s₂ :=
  callInst_freeCopy cfg m fr (runAt_reach_ownedLt cfg m f args o hs h) h₁ h₂

end LLVM2Lean.IR
