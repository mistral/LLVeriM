import Equiv.Whole.StartLinkOptnoneProof
import Equiv.Whole.StartLinkOptnoneStepProof
import LLVM2Lean.IR.Refine.Reloc.Walk

/-! # startlink (c4): the walk kit for the arms of `allOptnone_step4_stmt`

The arms (`CallArm`, `FnStepArm`, `EnvExitArm`, `FnResumeArm`, `EnvResumeArm`; their assembly is
`StartLinkOptnoneProof`) state that a step primitive commutes with `withOpt b` at a reached
configuration. Most of a primitive commutes from every state: `OptC b x` (`CommU (withOpt b) x`).
`OptC` is a plain definition, so that its rules key the walker's registry (`semwalk`), and `owalk`
is LLVM2Lean's generic walk (`walk_with`, `IR/Refine/Reloc/Walk.lean`) at `OptC`:

* the structure (`bind`, `map`, `discard`, the loops) from `CommU.closed` (`SemM.Closed`);
* the leaves of `StateMapComm` under `withOpt_wok`: the outcomes, `emit`, the oracle, the
  pure-memory primitives, the OS requests, the main-thread gate;
* the state: a `get` whose continuation does not read `allOptnone` (`optC_get_bind`, side condition
  `k (withOpt b s) = k s` by `rfl`), a `modify` commuting with `withOpt b` (`optC_modify`).

The only reader of `allOptnone` is `StG.exposureStands` inside `StG.exposedRes`, reached only for a
stamped `PPtr.noprov` (Resolve.lean:212-232); the pointer resolutions are proved here at a
stamp-free pointer, from the arms' `NoStamp`.
-/

open LLVM2Lean LLVM2Lean.IR FVM

namespace Equiv.Whole.StartLinkOptnone
set_option autoImplicit false

open Equiv.Whole.StateMapComm

/-- **`x` commutes with `withOpt b`** at every oracle, from every state (`CommU`), as a plain
definition: the property the walk `owalk` proves. -/
def OptC (b : Bool) {α : Type} (x : M α) : Prop := CommU (withOpt b) x

variable {α β γ : Type} {b : Bool}

/-- An arm from its primitive's `OptC`. -/
theorem OptC.at {x : M α} (h : OptC b x) (o : Orc) (s : St) :
    CommAt (withOpt b) o (fun t => t = s) x :=
  (h o).mono fun _ _ => trivial

/-! ## Structure -/

instance optC_closed (b : Bool) : SemM.Closed (ε := Outcome) (σ := St) (E := Event)
    (fun _ x => OptC b x) :=
  CommU.closed (withOpt b)

theorem optC_pure (a : α) : OptC b (pure a : M α) := fun _ => CommAt.pure a
theorem optC_throw (e : Outcome) : OptC b (throw e : M α) := fun _ => CommAt.throw e
theorem optC_throwThe (e : Outcome) : OptC b (throwThe Outcome e : M α) := fun _ => CommAt.throwThe e
theorem optC_bind {x : M α} {f : α → M β} (hx : OptC b x) (hf : ∀ a, OptC b (f a)) :
    OptC b (x >>= f) := SemM.Closed.bind (Φ := fun _ x => OptC b x) hx hf
theorem optC_map (g : α → β) {x : M α} (hx : OptC b x) : OptC b (g <$> x) :=
  SemM.Closed.map (Φ := fun _ x => OptC b x) g hx
theorem optC_discard {x : M α} (hx : OptC b x) : OptC b (Functor.discard x) :=
  SemM.Closed.discard (Φ := fun _ x => OptC b x) hx
theorem optC_mapM {f : α → M β} (hf : ∀ a, OptC b (f a)) (l : List α) : OptC b (l.mapM f) :=
  SemM.Closed.mapM (Φ := fun _ x => OptC b x) hf l
theorem optC_forIn {f : α → γ → M (ForInStep γ)} (hf : ∀ a c, OptC b (f a c)) (l : List α)
    (c : γ) : OptC b (forIn l c f) := SemM.Closed.forIn (Φ := fun _ x => OptC b x) hf l c
theorem optC_forIn_array {f : α → γ → M (ForInStep γ)} (hf : ∀ a c, OptC b (f a c)) (l : Array α)
    (c : γ) : OptC b (forIn l c f) := SemM.Closed.forIn_array (Φ := fun _ x => OptC b x) hf l c
theorem optC_foldlM {f : γ → α → M γ} (hf : ∀ c a, OptC b (f c a)) (l : List α) (c : γ) :
    OptC b (l.foldlM f c) := SemM.Closed.foldlM (Φ := fun _ x => OptC b x) hf l c
theorem optC_forM {f : α → M PUnit} (hf : ∀ a, OptC b (f a)) : ∀ l : List α, OptC b (l.forM f)
  | [] => optC_pure _
  | a :: l => optC_bind (hf a) fun _ => optC_forM hf l

attribute [semwalk] optC_pure optC_throw optC_throwThe optC_bind optC_map optC_discard optC_mapM
  optC_forIn optC_forIn_array optC_foldlM optC_forM

/-! ## State -/

/-- **`get >>= k`**, with a continuation that does not tell `withOpt b s` from `s`. -/
theorem optC_get_bind {k : St → M α} (hk : ∀ s, k (withOpt b s) = k s) (hc : ∀ s, OptC b (k s)) :
    OptC b (get >>= k) :=
  fun o => CommAt.get_bind (fun s _ => hk s) fun s _ => (hc s o).mono fun _ _ => trivial

/-- **`modify f`**, with `f` commuting with `withOpt b`. -/
theorem optC_modify {f : St → St} (hf : ∀ s, f (withOpt b s) = withOpt b (f s)) :
    OptC b (modify f : M PUnit) :=
  fun _ => CommAt.modify fun s _ => hf s

/-! ## Leaves -/

theorem optC_emit (e : Event) : OptC b (SemM.emit e : M Unit) := fun _ => CommAt.emit e
theorem optC_liftExcept (x : Except Outcome α) : OptC b (IR.liftExcept x : M α) :=
  fun _ => CommAt.liftExcept x
theorem optC_ub (why : String) : OptC b (ub why : M α) := fun _ => CommAt.ub why
theorem optC_unsupported (what : String) : OptC b (unsupported what : M α) :=
  fun _ => CommAt.unsupported what
theorem optC_throwIllFormed (what : String) : OptC b (throwIllFormed what : M α) :=
  fun _ => CommAt.throwIllFormed what
theorem optC_decode (k : ChoiceKind) (dec : Nat → α) : OptC b (FVM.decode k dec : M α) :=
  fun _ => CommAt.decode (withOpt_wok b) k dec
theorem optC_choose (k : ChoiceKind) : OptC b (FVM.choose k : M Nat) :=
  fun _ => CommAt.choose (withOpt_wok b) k
theorem optC_chooseInt : OptC b (FVM.chooseInt : M Nat) := optC_choose _
theorem optC_chooseEnv : OptC b (FVM.chooseEnv : M Nat) := optC_choose _
theorem optC_either (k : ChoiceKind) {x y : M α} (hx : OptC b x) (hy : OptC b y) :
    OptC b (FVM.either k x y) :=
  fun o => CommAt.either (withOpt_wok b) k (fun _ _ => trivial) (hx o) (hy o)
theorem optC_chooseDef (k : ChoiceKind) {defs : List (M α)} (hne : defs ≠ [])
    (hd : ∀ x ∈ defs, OptC b x) : OptC b (FVM.chooseDef k defs hne) :=
  fun o => CommAt.chooseDef (withOpt_wok b) k hne (fun _ _ => trivial) fun x hx => hd x hx o
theorem optC_getMem : OptC b (IR.getMem : M Mem) := fun _ => CommAt.getMem (withOpt_wok b)
theorem optC_setMem (mm : Mem) : OptC b (IR.setMem mm : M Unit) :=
  fun _ => CommAt.setMem (withOpt_wok b) mm
theorem optC_memRead (f : Mem → Except Outcome α) : OptC b (IR.memRead f : M α) :=
  fun _ => CommAt.memRead (withOpt_wok b) f
theorem optC_memWrite (f : Mem → Except Outcome Mem) : OptC b (IR.memWrite f : M Unit) :=
  fun _ => CommAt.memWrite (withOpt_wok b) f
theorem optC_liftMem (f : Mem → Except Outcome (α × Mem)) : OptC b (IR.liftMem f : M α) :=
  fun _ => CommAt.liftMem (withOpt_wok b) f
theorem optC_stackWrite (f : Stack → Except Outcome Stack) : OptC b (IR.stackWrite f : M Unit) :=
  fun _ => CommAt.stackWrite (withOpt_wok b) f
theorem optC_access (w : Who) (r : CReq α) : OptC b (LHeap.access (H := Mem) w r : M α) :=
  fun _ => CommAt.access (withOpt_wok b) w r
/-- An OS request at `Mem` is the plain one (`osReqPlain`): it reads or replaces the OS state. -/
theorem optC_osReq (w : Who) (r : OSReq α) : OptC b (LHeap.osReq (H := Mem) w r : M α) := by
  show OptC b (osReqPlain r : M α)
  cases r <;> simp only [osReqPlain]
  · exact optC_get_bind (fun _ => rfl) fun _ => optC_pure _
  · exact optC_modify fun _ => rfl
  · exact optC_pure _
  · exact optC_pure _
  · exact optC_get_bind (fun _ => rfl) fun _ => optC_pure _
  · exact optC_pure _
  · refine optC_get_bind (fun _ => rfl) fun _ => ?_
    split
    · exact optC_bind (optC_modify fun _ => rfl) fun _ => optC_pure _
    · exact optC_pure _

theorem optC_onMain [Who] {x : M α} (hx : OptC b x) : OptC b (Sys.onMain x) := by
  unfold Sys.onMain; split
  · exact hx
  · exact optC_unsupported _

theorem optC_popFrame {w : Who} : OptC b (popFrame : M Unit) :=
  popFrame_mem ▸ optC_bind (optC_memWrite _) fun _ => optC_modify fun _ => rfl

attribute [semwalk] optC_emit optC_liftExcept optC_ub optC_unsupported optC_throwIllFormed
  optC_decode optC_choose optC_chooseInt optC_chooseEnv optC_either optC_chooseDef optC_getMem
  optC_setMem optC_memRead optC_memWrite optC_liftMem optC_stackWrite optC_access optC_osReq
  optC_onMain optC_popFrame

/-- **`getAddrs >>= k`**, with a continuation that does not read the flag. -/
theorem optC_getAddrs_bind [Who] {k : Addrs → M α}
    (hk : ∀ a : Addrs, k { a with allOptnone := b } = k a) (hc : ∀ a, OptC b (k a)) :
    OptC b (getAddrs >>= k) := by
  have e : (getAddrs >>= k : M α) = get >>= fun s => k s.addrs := by
    simp only [getAddrs, bind_assoc, pure_bind]
  rw [e]
  exact optC_get_bind (fun s => hk s.addrs) fun s => hc _


/-! ## The walk -/

/-- **The `OptC` walk**: `walk_with` with `OptC`'s state rules, a read of the address table or a `get`
whose continuation does not read `allOptnone` (`optC_getAddrs_bind`, `optC_get_bind`) and a `modify` commuting with `withOpt b`
(`optC_modify`), each side condition by `rfl` at all transparency. -/
macro "owalk" : tactic => `(tactic| walk_with
  (state := first
    | with_reducible refine optC_getAddrs_bind (fun _ => by with_unfolding_all rfl) (fun _ => ?_)
    | with_reducible refine optC_get_bind (fun _ => by with_unfolding_all rfl) (fun _ => ?_)
    | with_reducible exact optC_modify (fun _ => by with_unfolding_all rfl))
  (leaf := first | exact optC_throw _ | exact optC_pure _))

/-! ## Resolving a stamp-free pointer -/

/- Exposure answers nothing for a pointer without a stamp, so `PPtr.resolveIn` of one does not read
`allOptnone`: c4 step 3's `StepProof.exposedRes_none` and `StepProof.resolveIn_withOpt`. -/

/-- **Resolving a pointer without an `inttoptr` stamp commutes with `withOpt b`**
(`PPtr.resolveR`): exposure, the only reader of `allOptnone`, answers only for a stamped pointer
(`StepProof.exposedRes_none`); the rest reads the memory's records and the activations. -/
theorem optC_resolveR [Who] (p : PPtr) (hp : Val.noStamp (.ptr p) = true) (n al : Nat)
    (call : Bool) : OptC b (p.resolveR n al call : M (PPtr × Nat)) := by
  cases p with
  | val q => exact optC_pure _
  | poison => exact optC_pure _
  | noprov a r sl st =>
    have hst : st = none := by simpa [Val.noStamp] using hp
    subst hst
    simp only [PPtr.resolveR]
    split
    · refine optC_get_bind (fun s => ?_) fun s => ?_
      · rw [StepProof.resolveIn_withOpt]; rfl
      · split
        · exact optC_ub _
        · exact optC_pure _
    · exact optC_pure _

/-- `PPtr.resolveP` of a pointer without a stamp (`optC_resolveR`). -/
theorem optC_resolveP [Who] (p : PPtr) (hp : Val.noStamp (.ptr p) = true) (n : Nat)
    (call : Bool) : OptC b (p.resolveP n call : M PPtr) := by
  unfold PPtr.resolveP
  exact optC_bind (optC_resolveR p hp n 1 call) fun _ => optC_pure _

/-! ## Boundary checks of a stamp-free value -/

/-- `bind`, with a continuation that commutes for the values the first computation returns
(`Rets`). -/
theorem optC_bind_of {P : α → Prop} {x : M α} {f : α → M β} (hx : OptC b x) (hr : Rets P x)
    (hf : ∀ a, P a → OptC b (f a)) : OptC b (x >>= f) :=
  fun o => (hx o).bind (Q := fun a _ => P a) (fun s l a t _ h => hr o s l a t h)
    fun a s ha => hf a ha o s trivial

/-- **No stamp at the top of a value**: a pointer without provenance carries no `inttoptr`
stamp. Weaker than `Val.noStamp`, which also looks into vectors and aggregates. -/
def TopNS : Val → Prop
  | .ptr (.noprov _ _ _ st) => st = none
  | _ => True

theorem topNS_of_noStamp {v : Val} (h : Val.noStamp v = true) : TopNS v := by
  cases v with
  | ptr p =>
    cases p with
    | noprov _ _ _ st => simpa [Val.noStamp, TopNS] using h
    | _ => trivial
  | _ => trivial

@[semwalk] theorem optC_fixedR [Who] (p : PPtr) : OptC b (p.fixedR : M (Option Fixed)) := by
  unfold PPtr.fixedR; owalk

@[semwalk] theorem optC_applyLeaf [Who] (md : ValMd) (v : Val) :
    OptC b (md.applyLeaf v : M Val) := by
  unfold ValMd.applyLeaf; owalk

@[semwalk] theorem optC_applyPoison [Who] (md : ValMd) (v : Val) :
    OptC b (md.applyPoison v : M Val) := by
  unfold ValMd.applyPoison; owalk

@[semwalk] theorem optC_checkDerefBytes [Who] (what attr : String) (p : Ptr) (n : Nat) :
    OptC b (checkDerefBytes what attr p n : M Unit) := by
  unfold checkDerefBytes; owalk

/-- A pointer's metadata check returns the pointer or poison: no new stamp. -/
theorem rets_applyLeaf [Who] (md : ValMd) {v : Val} (hv : TopNS v) :
    Rets TopNS (md.applyLeaf v : M Val) := by
  unfold ValMd.applyLeaf
  split
  · split
    · split <;> exact Rets.pure trivial
    · exact Rets.pure trivial
  · refine Rets.bind fun k => ?_
    split
    · split
      · exact Rets.pure trivial
      · split
        · exact Rets.pure trivial
        · exact Rets.pure hv
    · exact Rets.pure trivial
  · exact Rets.pure hv

theorem rets_applyPoison [Who] (md : ValMd) {v : Val} (hv : TopNS v) :
    Rets TopNS (md.applyPoison v : M Val) := by
  unfold ValMd.applyPoison
  split
  · exact Rets.bind fun _ => Rets.pure trivial
  · exact rets_applyLeaf md hv

/-- `checkAttrs`'s value before its metadata check keeps a top-level pointer as it is. -/
theorem topNS_prep (c : Option (FTy × BitVec 10)) (e : Bool) {v : Val} (hv : TopNS v) :
    TopNS (Val.noFPClass c (if e then v.poisonInts else v)) := by
  have h1 : TopNS (if e then v.poisonInts else v) := by
    cases e
    · exact hv
    · cases v <;> simp only [Val.poisonInts, TopNS] <;> trivial
  generalize (if e then v.poisonInts else v) = w at h1
  cases w with
  | ptr p => rw [Val.noFPClass_ptr]; exact h1
  | int w x =>
    rcases c with _ | ⟨f, mask⟩
    · trivial
    · simp only [Val.noFPClass, noFPClassLeaf]
      split <;> (try split) <;> (try split) <;> trivial
  | vec ls => rcases c with _ | ⟨f, mask⟩ <;> trivial
  | _ => rcases c with _ | ⟨f, mask⟩ <;> trivial

/-- **The boundary check of a value without a top-level stamp commutes with `withOpt b`**
(`checkAttrs`): its only pointer resolution is `dereferenceable` through a pointer without
provenance (`optC_resolveP`). -/
theorem optC_checkAttrs [Who] (what : String) (a : ParamAttrs) {v : Val} (hv : TopNS v) :
    OptC b (checkAttrs what a v : M Val) := by
  unfold checkAttrs
  walk_have
  · intros
    show OptC b _
    dsimp only
    refine optC_bind_of (optC_applyPoison _ _) (rets_applyPoison _ (topNS_prep _ _ hv))
      fun w hw => ?_
    owalk
    all_goals
      exact optC_resolveP _ (by simp only [TopNS] at hw; simp [Val.noStamp, hw]) _ _
  · owalk

/-! ## Operands (premise-free)

`Opd.eval` and `Const.eval` read the address table only for addresses (`addrOf`, `provRes`'s
`ctrIn`), never the flag, and resolve no pointer: a constant `inttoptr` stamps (`PPtr.stampR`), which
writes nothing. So operand evaluation commutes from every state; the stamp-freeness of what it
returns is a separate fact. The order is `Refine/Reloc/Call.lean`'s. -/

@[semwalk] theorem optC_asPtr (v : Val) : OptC b (Val.asPtr v : M PPtr) := by
  cases v <;> first | exact optC_pure _ | exact optC_throwThe _
@[semwalk] theorem optC_asInt (w' : Nat) (v : Val) : OptC b (Val.asInt (m := M) w' v) := by unfold Val.asInt; owalk
@[semwalk] theorem optC_asIntLanes (w' : Nat) (v : Val) : OptC b (Val.asIntLanes (m := M) w' v) := by
  unfold Val.asIntLanes; owalk
@[semwalk] theorem optC_asBytes (v : Val) : OptC b (Val.asBytes (m := M) v) := by unfold Val.asBytes; owalk
@[semwalk] theorem optC_cast (op fl n v a) : OptC b (Val.cast (m := M) op fl n v a) := by
  unfold Val.cast; owalk
@[semwalk] theorem optC_asVec (v : Val) : OptC b (Val.asVec (m := M) v) := by unfold Val.asVec; owalk
@[semwalk] theorem optC_ibinRun (op fl n) (x y : PVal n) : OptC b (IBinOp.run (m := M) op fl x y) := by
  unfold IBinOp.run; owalk
@[semwalk] theorem optC_ibinRunLanes (op fl n) (xs ys : List (PVal n)) :
    OptC b (IBinOp.runLanes (m := M) op fl xs ys) := by unfold IBinOp.runLanes; owalk
@[semwalk] theorem optC_getDefined (why n) (x : PVal n) : OptC b (PVal.getDefined (m := M) why x) := by
  unfold PVal.getDefined; owalk
@[semwalk] theorem optC_binOp (op fl n a c) : OptC b (Val.binOp (m := M) op fl n a c) := by
  unfold Val.binOp; owalk
@[semwalk] theorem optC_gepWalk [Who] (a0 a1) : OptC b (gepWalk (H := Mem) a0 a1) := by
  induction a1 generalizing a0 with
  | nil => unfold gepWalk; owalk
  | cons i is ih => cases a0 <;> unfold gepWalk <;> owalk <;> exact ih _
@[semwalk] theorem optC_gepTerms [Who] (srcTy x) : OptC b (gepTerms (H := Mem) srcTy x) := by
  unfold gepTerms; owalk
@[semwalk] theorem optC_blockSize? [Who] (bl) : OptC b (blockSize? (H := Mem) bl) := by
  unfold blockSize?; owalk
@[semwalk] theorem optC_blockAddr? [Who] (bl) : OptC b (blockAddr? (H := Mem) bl) := by
  unfold blockAddr?; owalk
@[semwalk] theorem optC_gep [Who] (fl srcTy base idxs as) : OptC b (gep (H := Mem) fl srcTy base idxs as) := by
  unfold gep; owalk
@[semwalk] theorem optC_bitLanes [Who] (n x) : OptC b (Val.bitLanes (H := Mem) n x) := by
  unfold Val.bitLanes; owalk
@[semwalk] theorem optC_byteResolveR [Who] (bb) : OptC b (Byte.resolveR (H := Mem) bb) := by
  unfold Byte.resolveR; owalk
@[semwalk] theorem optC_bytesResolveR [Who] (bs) : OptC b (Bytes.resolveR (H := Mem) bs) := by
  unfold Bytes.resolveR; owalk
@[semwalk] theorem optC_bytesCastR [Who] (t bs) : OptC b (Bytes.castR (H := Mem) t bs) := by
  unfold Bytes.castR; owalk
@[semwalk] theorem optC_bitcastLanesVal [Who] (src dst v) : OptC b (bitcastLanesVal (H := Mem) src dst v) := by
  unfold bitcastLanesVal; owalk
@[semwalk] theorem optC_bitcastVal [Who] (src dst v) : OptC b (bitcastVal (H := Mem) src dst v) := by
  unfold bitcastVal; owalk
@[semwalk] theorem optC_checkR [Who] (p n a acc) : OptC b (checkR (H := Mem) p n a acc) := by
  unfold checkR; owalk
@[semwalk] theorem optC_exposeR [Who] (q) : OptC b (exposeR (H := Mem) q) := by unfold exposeR; owalk
@[semwalk] theorem optC_castR [Who] (d p) : OptC b (PPtr.castR (H := Mem) d p) := by
  unfold PPtr.castR; owalk
@[semwalk] theorem optC_addrR [Who] (p) : OptC b (PPtr.addrR (H := Mem) p) := by unfold PPtr.addrR; owalk
@[semwalk] theorem optC_toIntR [Who] (bb p) : OptC b (PPtr.toIntR (H := Mem) bb p) := by
  unfold PPtr.toIntR; owalk
@[semwalk] theorem optC_stampR [Who] (p) : OptC b (PPtr.stampR (H := Mem) p) := by
  unfold PPtr.stampR; owalk
@[semwalk] theorem optC_castVal [Who] (op fl src dst v) : OptC b (castVal (H := Mem) op fl src dst v) := by
  unfold castVal; owalk
@[semwalk] theorem optC_asIdx [Who] (x) : OptC b (Val.asIdx (H := Mem) x) := by unfold Val.asIdx; owalk
@[semwalk] theorem optC_addrOf [Who] (what x) : OptC b (addrOf (H := Mem) what x) := by unfold addrOf; owalk
@[semwalk] theorem optC_provRes [Who] (ρ sl v) : OptC b (provRes (H := Mem) ρ sl v) := by
  unfold provRes; owalk

mutual
@[semwalk] theorem optC_constEval [Who] : (c : Const) → OptC b (Const.eval (H := Mem) c)
  | .vec _ cs => by have := optC_constEvalList cs; unfold Const.eval; owalk
  | .arr _ cs => by have := optC_constEvalList cs; unfold Const.eval; owalk
  | .struct _ cs => by have := optC_constEvalList cs; unfold Const.eval; owalk
  | .bin _ _ _ a c => by
    have := optC_constEval a; have := optC_constEval c; unfold Const.eval; owalk
  | .cast _ _ _ _ c => by have := optC_constEval c; unfold Const.eval; owalk
  | .gep _ _ bb cs => by
    have := optC_constEval bb; have := optC_constEvalList cs; unfold Const.eval; owalk
  | .int .. | .poison _ | .undef _ | .null _ | .zero _ | .global .. | .func _ | .extern _
  | .blockaddr .. => by unfold Const.eval; owalk
@[semwalk] theorem optC_constEvalList [Who] : (cs : List Const) → OptC b (Const.evalList (H := Mem) cs)
  | [] => by unfold Const.evalList; owalk
  | c :: cs => by
    have := optC_constEval c; have := optC_constEvalList cs; unfold Const.evalList; owalk
end

@[semwalk] theorem optC_opdEval [Who] (ρ : Env) (o : Opd) : OptC b (o.eval ρ : M Val) := by
  unfold Opd.eval; owalk

@[semwalk] theorem optC_evalList [Who] (ρ : Env) (os : List Opd) :
    OptC b (Opd.evalList ρ os : M (List Val)) := by
  unfold Opd.evalList; exact optC_mapM (fun o => optC_opdEval ρ o) os

/-! ## `CallArm` -/

/-- `List.mapM` with a body that commutes at the list's members. -/
theorem optC_mapM_mem {f : α → M β} : ∀ (l : List α), (∀ a ∈ l, OptC b (f a)) → OptC b (l.mapM f)
  | [], _ => optC_pure _
  | a :: l, h => by
    rw [List.mapM_cons]
    exact optC_bind (h a (List.mem_cons_self ..)) fun _ =>
      optC_bind (optC_mapM_mem l fun x hx => h x (List.mem_cons_of_mem _ hx)) fun _ => optC_pure _

@[semwalk] theorem optC_func? [Who] (m : Module) (f : FnId) : OptC b (m.func? f : M Func) := by
  unfold Module.func?; owalk

@[semwalk] theorem optC_decl? [Who] (m : Module) (d : DeclId) : OptC b (m.decl? d : M Decl) := by
  unfold Module.decl?; owalk

@[semwalk] theorem optC_enterActive [Who] (m : Module) (f : FnId) :
    OptC b (enterActive m f : M Unit) := by
  unfold enterActive; owalk

@[semwalk] theorem optC_pushAct [Who] (a : FnAttrs) : OptC b (pushAct a : M Unit) := by
  unfold pushAct; owalk

@[semwalk] theorem optC_bindRoots [Who] (cfg : SemCfg) (eff : MemEffects) (ps : List ParamAttrs)
    (args : List Val) : OptC b (bindRoots cfg eff ps args : M (List Val)) := by
  unfold bindRoots; owalk

@[semwalk] theorem optC_vaTakeCall [Who] :
    OptC b (vaTakeCall : M (Option (List (Ty × Option (Nat × Nat))))) := by
  unfold vaTakeCall; owalk

@[semwalk] theorem optC_vaPrep [Who] (fn : Func) (args : List Val)
    (ins : List (Ty × Option (Nat × Nat))) : OptC b (vaPrep fn args ins : M VaPrep) := by
  unfold vaPrep; owalk

theorem optC_initFn [Who] (cfg : SemCfg) (m : Module) (f : FnId) (args : List Val)
    (site : FnAttrs) (hargs : ∀ v ∈ args, TopNS v) :
    OptC b (initFn cfg m f args site : M FnFrame) := by
  unfold initFn
  refine optC_bind (optC_func? m f) fun fn => ?_
  walk_have
  · intros
    show OptC b _
    refine optC_bind (optC_mapM_mem _ fun x hx => ?_) fun _ => ?_
    rotate_left
    · owalk
    obtain ⟨v, a⟩ := x
    exact optC_checkAttrs _ _ (hargs v (List.of_mem_zip hx).1)
  · owalk

theorem optC_vaInit [Who] (cfg : SemCfg) (m : Module) (f : FnId) (args : List Val)
    (site : FnAttrs) (hargs : ∀ v ∈ args, TopNS v) :
    OptC b (vaInit cfg m f args site : M FnFrame) := by
  unfold vaInit
  refine optC_bind (optC_func? m f) fun fn => ?_
  refine optC_bind (by owalk) fun pr => ?_
  walk_have
  · intros
    show OptC b _
    refine optC_bind (optC_initFn cfg m f _ site fun v hv => hargs v (List.mem_of_mem_take hv))
      fun _ => ?_
    owalk
  · owalk

/-- **Setting up a call commutes with `withOpt b`** when its arguments carry no top-level stamp
(`init`): the only pointer resolution is `checkAttrs`'s, at a parameter (`optC_checkAttrs`). -/
theorem optC_init [Who] (cfg : SemCfg) (m : Module) (c : CallTarget)
    (hargs : ∀ v ∈ c.args, TopNS v) : OptC b (init cfg m c : M CallFrame) := by
  unfold init
  split
  · refine optC_bind (by owalk) fun _ => ?_
    walk_have
    · intros
      show OptC b _
      refine optC_bind (optC_func? m _) fun fn => ?_
      split
      · exact optC_bind (optC_vaInit cfg m _ _ _ hargs) fun _ => optC_pure _
      · exact optC_bind (optC_initFn cfg m _ _ _ hargs) fun _ => optC_pure _
    · owalk
  · owalk
  · owalk

/-- **(c4) arm `init`**, proved: a reached call's arguments hold no stamp (`NoStamp`). -/
theorem callArm : CallArm := by
  intro p m file f args o c st s b hx
  exact (@optC_init b Who.main {} m c fun v hv =>
    topNS_of_noStamp (hx.2.2.2.2.1 v (List.mem_append_left _ hv))).at o s

/-! ## `EnvResumeArm` -/

/-- **Resuming an environment frame commutes with `withOpt b`**, from every state: the frame
reads the callee's late claims (`Act.cbLate`), notes the held pointers (`StG.noteHeld`, which reads
`addrs.named`, not the flag) and escapes the result in memory. -/
theorem optC_envResume (e : EnvFrame) (r : Ret) :
    OptC b (EnvFrame.resume e r : M (CallFrame ⊕ Ret)) := by
  cases r <;> simp only [EnvFrame.resume, wholeMem_mem] <;> owalk

/-- **(c4) arm `EnvFrame.resume`**, proved (it needs no premise: `optC_envResume`). -/
theorem envResumeArm : EnvResumeArm := by
  intro p m file f args o r e st s b _
  exact (optC_envResume e r).at o s

end Equiv.Whole.StartLinkOptnone
