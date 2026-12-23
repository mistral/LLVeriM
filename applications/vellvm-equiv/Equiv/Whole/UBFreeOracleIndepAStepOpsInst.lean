import Equiv.Whole.UBFreeOracleIndepAStepOpsTerm
import Equiv.Whole.UBFreeOracleIndepAOps
import Equiv.Whole.UBFreeOracleIndepBBridge

/-!
# Oracle independence (A): `InstCase` of `StepSimAOn .ops`, and `StepSimAOn .ops`

`UBFreeOracleIndepAStepOps.InstCase` is proved. With `TermCase`
(`UBFreeOracleIndepAStepOpsTerm.termCase`), the target is `StepSimAOn .ops`.

* `selfT_inst`: one non-memory F4 instruction of kind `.ops` (`instL4 false ha i`, `instKind i =
  .ops`, `gepOkL i`): `fnStep`'s generic arm (`checkInstEffect; exec; checkCasWrite; poisonInits;
  nosyncLate`) is `SelfR (fun _ => True)` when the registers have no pointer without provenance
  (`NoNoprov`). The pure operations go through the `*_MG` lemmas and `SelfR.liftExcept'`, the
  operands through `selfT_opdEval`. A `cast` (trunc/zext/sext on integers under `instL4`) gives no
  pointer, so its `provRes` is `pure`. A `getelementptr`'s base has provenance (`selfP_opd`, from the
  registers' `NoNoprov` and `keeps_constEval`), so `gep` reads only the base block's size
  (`selfR_blockSize`, blind under `AddrRen`); `gepOkL` excludes the `nusw`/`nuw`-alone path that
  reads the block's address.
* `freeze` is of kind `.ops` but is not in `instL4 false` (F4 has `fr = false`): such a frame is
  vacuous, not simulated.
* `selfT_fnStep_inst`: `fnStep {} m fr` at such a frame is `SelfR (fun _ => True)`.
* `instCase : InstCase`: `RSI.toRS` of that fact. `InvOwn4` at the `o` side gives the registers'
  `NoNoprov` (`VOwned`'s `VLive`, `noNoprov_of_vLive`), `Setting` gives `InF4L` and `NoWrapGep`
  gives `NoWrapGepL` (`noWrapGepL_of_setting`), and `LibOk` makes the environment answers those of
  `Orc.zero`.
* `stepSimA_ops : StepSimAOn .ops`.

For `@main` of `data/fn-call/fn_call_ptr_local.ll`, pc 4 (`add`) meets `InstCase`'s
premise, pc 3 (`load`) does not; a `freeze` is not `instL4 false`, and a
`getelementptr nusw` (without `inbounds`) is not `gepOkL`.

**Status: statements and proofs**, with no `sorry`. No new statement besides
the helper Prop `SelfP`.
-/

namespace Equiv.Whole.UBFreeOracleIndepAStepOpsInst
open LLVM2Lean FVM LLVM2Lean.IR FVM.SemM
open Equiv.Whole Equiv.Whole.UBFreeOracleIndepB Equiv.Whole.UBFreeOracleIndepARoute
open Equiv.Whole.UBFreeOracleIndepAStepKind Equiv.Whole.UBFreeOracleIndepAStepOps
open Equiv.Whole.UBFreeOracleIndepAStepOpsTerm
open Equiv.Whole.UBFreeOracleIndepAOps (PK VK NoNoprov Keeps keeps_opdEval keeps_constEval
  noNoprov_of_vLive VK.mono)
open Equiv.Ops (binOp_MG_all icmp_MG_all select_MG_all extractValue_MG insertValue_MG
  extractElement_MG insertElement_MG shuffle_MG cast_MG_all)
set_option autoImplicit false

/-! ## Self-relation with a result predicate -/

/-- `x` is related to itself with equal results that satisfy `P`. -/
def SelfP {α : Type} (J : Mem → Prop) (P : α → Prop) (x : M α) : Prop :=
  RSI (fun s => J s.mem) (fun a b => a = b ∧ P a) x x

section
variable {J : Mem → Prop}

theorem SelfP.bind {α β : Type} {P : α → Prop} {x : M α} {f : α → M β} (hx : SelfP J P x)
    (hf : ∀ a, P a → SelfR J (f a)) : SelfR J (x >>= f) :=
  RSI.bind hx fun a _ h => h.1 ▸ hf a h.2

theorem SelfP.throw' {α : Type} {P : α → Prop} (e : Outcome) : SelfP J P (throw e : M α) :=
  RSI.throw e

theorem SelfP.liftExcept' {α : Type} {P : α → Prop} (e : Except Outcome α)
    (h : ∀ v, e = .ok v → P v) : SelfP J P (IR.liftExcept e : M α) := by
  cases e with
  | error e => exact RSI.throw e
  | ok v => exact RSI.pure ⟨rfl, h v rfl⟩

/-- A self-related program whose results all satisfy `P` (from any table and memory). -/
theorem selfP_of {α : Type} {P : α → Prop} {x : M α} (h : SelfR J x)
    (hk : ∀ a mm, Keeps a mm P x) : SelfP J P x := by
  intro o o' s s' l r t he hI hI' hs hx
  rcases h o o' s s' l r t he hI hI' hs hx with h1 | h1 | ⟨r', t', hy, hR, ht, h3, h4⟩
  · exact .inl h1
  · exact .inr (.inl h1)
  · refine .inr (.inr ⟨r', t', hy, ?_, ht, h3, h4⟩)
    have hP := (hk s.addrs s.mem o s l r t rfl rfl hx).2.2
    cases r <;> cases r' <;> simp only [ResRelU] at hR ⊢
    · exact hR
    · exact ⟨hR, hP _ (congrArg Except.ok hR ▸ rfl)⟩

end

/-! ## Operands and pointers -/

section
variable [Who]

/-- An F4 operand, from registers without pointers lacking provenance, has none. -/
theorem selfP_opd {ρ : Env} (hρ : ∀ (l : Nat) (v : Val), ρ[l]? = some v → NoNoprov v)
    (o : Opd) (h : Equiv.Corr.opdL4 o = true) :
    SelfP (fun _ => True) NoNoprov (o.eval ρ : M Val) :=
  selfP_of (selfT_opdEval ρ o h) fun a mm =>
    Keeps.mono (keeps_opdEval (a := a) (mm := mm) hρ o h) fun _ hv =>
      VK.mono (fun _ _ => trivial) hv

omit [Who] in
theorem selfR_asPtr_bind {β : Type} {v : Val} {f : PPtr → M β} (hv : NoNoprov v)
    (hf : ∀ p, PK false (fun _ => True) p → SelfR (fun _ => True) (f p)) :
    SelfR (fun _ => True) (v.asPtr >>= f) := by
  cases hv with
  | ptr p hp => rw [Val.asPtr_ptr, pure_bind]; exact hf p hp
  | _ => exact RSI.bind (Rv := fun (_ _ : PPtr) => False) (RSI.throw _) fun _ _ h => h.elim

omit [Who] in
theorem selfT_asInt (w : Nat) (v : Val) : SelfR (fun _ => True) (v.asInt w : M (PVal w)) := by
  unfold Val.asInt
  split
  · split
    · exact SelfR.pure' _
    · exact SelfR.throwIllFormed' _
  · exact SelfR.throwIllFormed' _

/-! ## `getelementptr` -/

/-- A block's size is the same in renamed memories. -/
theorem selfR_blockSize (b : BlockId) : SelfR (fun _ => True) (blockSize? b : M (Option Nat)) := by
  have e : (blockSize? b : M (Option Nat)) = memRead (fun m => .ok ((m.meta? b).map (·.size))) := by
    rw [blockSize?_mem]; apply SemM.ext; intro o s; rw [run_memRead_at]; rfl
  rw [e]
  refine SelfR.memRead' fun m m' hm _ _ => ?_
  have h := congrArg (Option.map (·.size)) (AddrRen.meta?_blind hm b)
  simp only [Option.map_map] at h
  exact h

omit [Who] in
theorem selfR_gepWalk : ∀ (t : Ty) (is : List Int),
    SelfR (fun _ => True) (gepWalk t is : M (List Int))
  | _, [] => by simp only [gepWalk]; exact SelfR.pure' _
  | t, i :: is => by
    cases t <;> simp only [gepWalk]
    all_goals first
      | exact SelfR.throwIllFormed' _
      | exact SelfR.bind (selfR_gepWalk _ is) fun _ => SelfR.pure' _
      | skip
    split
    · split
      · exact SelfR.bind (selfR_gepWalk _ is) fun _ => SelfR.pure' _
      · exact SelfR.throwIllFormed' _
    · exact SelfR.throwIllFormed' _

omit [Who] in
theorem selfR_gepTerms (t : Ty) (is : List Int) :
    SelfR (fun _ => True) (gepTerms t is : M (List Int)) := by
  cases is with
  | nil => exact SelfR.pure' _
  | cons i is => exact SelfR.bind (selfR_gepWalk _ is) fun _ => SelfR.pure' _

/-- **`getelementptr` off a base with provenance** (or poison), without the `nusw`/`nuw`-alone
path (`gepOkL`): the same at renamed states. -/
theorem selfR_gep (fl : GepFlags) (t : Ty) {p : PPtr} (hp : PK false (fun _ => True) p)
    (idxs : List ((w : Nat) × PVal w)) (as : AddrSpace)
    (hg : (fl.inbounds || !(fl.nusw || fl.nuw)) = true) :
    SelfR (fun _ => True) (gep fl t p idxs as : M PPtr) := by
  unfold gep
  split
  case h_2 => exact SelfR.pure' _
  dsimp only
  split
  · exact SelfR.pure' _
  split
  · exact SelfR.pure' _
  refine SelfR.bind (selfR_gepTerms _ _) fun ts => ?_
  refine SelfR.bind (selfR_gepTerms _ _) fun us => ?_
  split
  · exact SelfR.pure' _
  rcases p with q | ⟨a, r, sole, st⟩ | _
  rotate_right
  · exact SelfR.pure' _
  rotate_right
  · exact absurd hp (by simp [PK])
  all_goals dsimp only
  all_goals
    repeat' first
      | exact SelfR.pure' _
      | exact SelfR.throw' _
      | refine SelfR.bind (SelfR.throw' _) fun _ => ?_
      | refine SelfR.bind (selfR_blockSize _) fun _ => ?_
      | split
  all_goals
    exfalso
    have hfl : ¬(!(fl.inbounds || fl.nusw || fl.nuw) ||
        (List.map (fun x => x.fst) ‹List (Int × Bool × Bool)›).all fun x => x == 0) = true := by
      assumption
    have hin : ¬fl.inbounds = true := by assumption
    revert hg hfl hin
    generalize (List.map (fun x => x.fst) ‹List (Int × Bool × Bool)›).all _ = z
    rcases fl with ⟨_ | _, _ | _, _ | _⟩ <;> revert z <;> decide

/-! ## One instruction -/

/-- **One non-memory F4 instruction of kind `.ops`** (`fnStep`'s generic arm) is the same at
renamed states, given registers without pointers lacking provenance. -/
theorem selfT_inst (cfg : SemCfg) (m : Module) (fn : Func) (l : Label) (ρ : Env) {ha : Bool}
    (i : Inst) (hi : Equiv.Corr.instL4 false ha i = true) (hk : instKind i = .ops)
    (hg : gepOkL i = true) (hρ : ∀ (l : Nat) (v : Val), ρ[l]? = some v → NoNoprov v) :
    SelfR (fun _ => True) (do
        let (ur, pz) ← checkInstEffect ρ i
        let v ← i.exec ρ ur cfg.fp (i.i2pSlice fn l) m.target
        checkCasWrite ρ i v
        poisonInits pz
        nosyncLate m i
        pure v : M Val) := by
  have hO := selfT_opdEval ρ
  cases i with
  | bin op fl w x y =>
    simp only [Equiv.Corr.instL4, Bool.and_eq_true] at hi
    simp only [checkInstEffect, checkCasWrite, poisonInits, nosyncLate, Inst.syncAtomic?, Inst.exec,
      pure_bind, bind_pure, bind_assoc]
    exact SelfR.bind (hO x hi.1) fun va => SelfR.bind (hO y hi.2) fun vb =>
      (binOp_MG_all (H := Mem) op fl w va vb) ▸ SelfR.liftExcept' _
  | icmp p sg t x y =>
    simp only [Equiv.Corr.instL4, Bool.and_eq_true] at hi
    obtain ⟨⟨ht, hx⟩, hy⟩ := hi
    simp only [checkInstEffect, checkCasWrite, poisonInits, nosyncLate, Inst.syncAtomic?, Inst.exec,
      pure_bind, bind_pure, bind_assoc]
    obtain ⟨w, hw⟩ : ∃ w, ∀ x y : Val, icmpVal (H := Mem) p sg t x y = Val.icmp p sg w x y := by
      cases t with
      | int w => exact ⟨w, fun _ _ => rfl⟩
      | vec n e =>
        cases e with
        | int w => exact ⟨w, fun _ _ => rfl⟩
        | _ => simp [Equiv.Corr.intOrVecL, Equiv.Corr.intTyL, Equiv.Corr.vecIntL] at ht
      | _ => simp [Equiv.Corr.intOrVecL, Equiv.Corr.intTyL, Equiv.Corr.vecIntL] at ht
    exact SelfR.bind (hO x hx) fun va => SelfR.bind (hO y hy) fun vb =>
      (hw va vb).symm ▸ (icmp_MG_all (H := Mem) p sg w va vb) ▸ SelfR.liftExcept' _
  | select ct t c x y =>
    simp only [Equiv.Corr.instL4, Bool.and_eq_true] at hi
    obtain ⟨⟨⟨⟨_, _⟩, hc'⟩, hx⟩, hy⟩ := hi
    simp only [checkInstEffect, checkCasWrite, poisonInits, nosyncLate, Inst.syncAtomic?, Inst.exec,
      pure_bind, bind_pure, bind_assoc]
    exact SelfR.bind (hO c hc') fun vc => SelfR.bind (hO x hx) fun va => SelfR.bind (hO y hy) fun vb =>
      (select_MG_all (H := Mem) t vc va vb) ▸ SelfR.liftExcept' _
  | extractValue t x is =>
    simp only [Equiv.Corr.instL4, Bool.and_eq_true] at hi
    simp only [checkInstEffect, checkCasWrite, poisonInits, nosyncLate, Inst.syncAtomic?, Inst.exec,
      pure_bind, bind_pure, bind_assoc]
    exact SelfR.bind (hO x hi.2) fun va => (extractValue_MG (H := Mem) va is) ▸ SelfR.liftExcept' _
  | insertValue t x et e is =>
    simp only [Equiv.Corr.instL4, Bool.and_eq_true] at hi
    obtain ⟨⟨⟨_, hx⟩, _⟩, he⟩ := hi
    simp only [checkInstEffect, checkCasWrite, poisonInits, nosyncLate, Inst.syncAtomic?, Inst.exec,
      pure_bind, bind_pure, bind_assoc]
    exact SelfR.bind (hO x hx) fun va => SelfR.bind (hO e he) fun ve =>
      (insertValue_MG (H := Mem) va ve is) ▸ SelfR.liftExcept' _
  | extractElement t x iw j =>
    simp only [Equiv.Corr.instL4, Bool.and_eq_true] at hi
    obtain ⟨⟨_, hx⟩, hj⟩ := hi
    simp only [checkInstEffect, checkCasWrite, poisonInits, nosyncLate, Inst.syncAtomic?, Inst.exec,
      pure_bind, bind_pure, bind_assoc]
    exact SelfR.bind (hO x hx) fun va => SelfR.bind (hO j hj) fun vj =>
      (extractElement_MG (H := Mem) t iw va vj) ▸ SelfR.liftExcept' _
  | insertElement t x e iw j =>
    simp only [Equiv.Corr.instL4, Bool.and_eq_true] at hi
    obtain ⟨⟨⟨_, hx⟩, he⟩, hj⟩ := hi
    simp only [checkInstEffect, checkCasWrite, poisonInits, nosyncLate, Inst.syncAtomic?, Inst.exec,
      pure_bind, bind_pure, bind_assoc]
    exact SelfR.bind (hO x hx) fun va => SelfR.bind (hO e he) fun ve => SelfR.bind (hO j hj) fun vj =>
      (insertElement_MG (H := Mem) t iw va ve vj) ▸ SelfR.liftExcept' _
  | shuffleVector t x y mask =>
    simp only [Equiv.Corr.instL4, Bool.and_eq_true] at hi
    obtain ⟨⟨_, hx⟩, hy⟩ := hi
    simp only [checkInstEffect, checkCasWrite, poisonInits, nosyncLate, Inst.syncAtomic?, Inst.exec,
      pure_bind, bind_pure, bind_assoc]
    exact SelfR.bind (hO x hx) fun va => SelfR.bind (hO y hy) fun vb =>
      (shuffle_MG (H := Mem) t.vecElt va vb mask) ▸ SelfR.liftExcept' _
  | cast op fl src dst x =>
    simp only [Equiv.Corr.instL4, Bool.and_eq_true, decide_eq_true_eq] at hi
    obtain ⟨⟨⟨hop, hs⟩, hd'⟩, hx⟩ := hi
    simp only [checkInstEffect, checkCasWrite, poisonInits, nosyncLate, Inst.syncAtomic?, Inst.exec,
      pure_bind, bind_pure, bind_assoc]
    have hpr : ∀ v : Val, (∀ p, v ≠ .ptr p) →
        provRes (H := Mem) ρ (Inst.i2pSlice fn l (.cast op fl src dst x)) v = pure v := by
      intro v hv
      unfold provRes
      split
      · rfl
      · exact absurd rfl (hv _)
      · rfl
    have hcv : ∀ u : Val, SelfP (fun _ => True) (fun v : Val => ∀ p, v ≠ .ptr p)
        (castVal (H := Mem) op fl src dst u : M Val) := by
      intro u
      have hc1 : ∀ w w', SelfP (fun _ => True) (fun v : Val => ∀ p, v ≠ .ptr p)
          (Val.cast (m := M) op fl w w' u) := fun w w' =>
        (cast_MG_all (H := Mem) op fl w w' u) ▸ SelfP.liftExcept' _ fun _ hv => I.cast_notPtr hv
      rcases hop with rfl | rfl | rfl <;> (simp only [castVal]; split) <;>
        first | exact hc1 _ _ | exact SelfP.throw' _
    exact SelfR.bind (hO x hx) fun va => SelfP.bind (hcv va) fun v hv =>
      (hpr v hv).symm ▸ SelfR.pure' _
  | call c =>
    simp only [instKind] at hk
    split at hk <;> cases hk
  | alloca t cw cnt al sd => cases hk
  | load t p al vol md atm sp => cases hk
  | store t v p al vol atm sp => cases hk
  | gep fl t bo is as =>
    simp only [Equiv.Corr.instL4, Bool.and_eq_true] at hi
    obtain ⟨⟨⟨_, hb⟩, his⟩, _⟩ := hi
    simp only [gepOkL] at hg
    simp only [checkInstEffect, checkCasWrite, poisonInits, nosyncLate, Inst.syncAtomic?, Inst.exec,
      pure_bind, bind_assoc]
    refine SelfP.bind (selfP_opd hρ bo hb) fun v hv => selfR_asPtr_bind hv fun q hq => ?_
    refine SelfR.bind (SelfR.mapM_mem is fun x hx => ?_) fun xs => ?_
    · exact SelfR.bind (hO x.2 (List.all_eq_true.mp his x hx)) fun w =>
        SelfR.bind (selfT_asInt _ w) fun _ => SelfR.pure' _
    · exact SelfR.bind (selfR_gep fl t hq xs as hg) fun _ => SelfR.pure' _
  | _ => simp [Equiv.Corr.instL4] at hi

/-- **`fnStep` at an instruction of kind `.ops`** of an F4 block is blind (no memory invariant),
given registers without pointers lacking provenance. -/
theorem selfT_fnStep_inst (cfg : SemCfg) (m : Module) (fr : FnFrame) (fn : Func) (b : Block)
    (i : Inst) (hfn : m.funcs[fr.fn]? = some fn) (hb : fn.blocks[fr.blk]? = some b)
    (hin : b.insts[fr.pc]? = some i) (hk : instKind i = .ops) {ha : Bool}
    (hi : Equiv.Corr.instL4 false ha i = true) (hg : gepOkL i = true)
    (hρ : ∀ (l : Nat) (v : Val), fr.env[l]? = some v → NoNoprov v) :
    SelfR (fun _ => True) (fnStep cfg m fr : M StepRes) := by
  unfold fnStep
  simp only [Module.func?, hfn, Func.block?, hb, pure_bind]
  split
  · rename_i c hc
    rw [hin] at hc; cases hc
    simp only [instKind] at hk
    split at hk <;> cases hk
  · rename_i hc
    rw [hin] at hc; cases hc
    cases hk
  · rename_i i' _ _ hc
    rw [hin] at hc; cases hc
    have hx := SelfR.bind (selfT_inst cfg m fn fr.blk fr.env i hi hk hg hρ) fun v =>
      SelfR.pure' (J := fun _ => True)
        (.inl (.fn { fr with pc := fr.pc + 1, env := fr.env.push v }) : StepRes)
    simpa only [bind_assoc, pure_bind] using hx
  · rename_i hc
    rw [hin] at hc; cases hc

end

/-- **`InstCase`**: at an `.ops` frame whose instruction runs, the two runs of `fnStep` agree:
the step is blind with no memory invariant (`selfT_fnStep_inst`), given the registers'
`NoNoprov` (from `InvOwn4` at the `o` side), and `LibOk` makes the environment answers those of
`Orc.zero`. -/
theorem instCase : InstCase := by
  intro p m file hs hg f args hst o hl fr st s s' hx hx' hr hi hi' fn b hfn hb hP
  obtain ⟨i, hin, hik⟩ := hP
  have hng := noWrapGepL_of_setting hs hg
  obtain ⟨hp, hsc, hc, -, -⟩ := hs
  have hm : Equiv.Corr.InF4L m := Equiv.Corr.inF4L_of_corrP (Equiv.Corr.lower_F4 p hp) hp hsc hc
  have hbm := UBFreeOracleIndepAStepTriv.blockL4_of hm (Array.mem_of_getElem? hfn)
    (Array.mem_of_getElem? hb)
  have hiL := List.all_eq_true.mp hbm.1 i (List.mem_of_getElem? hin)
  have hgo := hng fn (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hfn)) b
    (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hb)) i (List.mem_of_getElem? hin)
  have hρ : ∀ (l : Nat) (v : Val), fr.env[l]? = some v → NoNoprov v := fun _ v h =>
    noNoprov_of_vLive (hi.2.2.1.1 v (Array.mem_toList_iff.mpr (Array.mem_of_getElem? h))).1
  have hS := @selfT_fnStep_inst Who.main {} m fr fn b i hfn hb hin hik _ hiL hgo hρ
  have he : o.env = Orc.zero.env := funext fun n => by rw [hl.2 n]; rfl
  intro l r t hrun
  exact RSI.toRS hS o Orc.zero s s' l r t he trivial trivial hr hrun

/-- **`StepSimAOn .ops`**, from its two cases. -/
theorem stepSimA_ops : StepSimAOn .ops := stepSimA_ops_of_cases instCase termCase

/-! ## Rule 6

`@main` (function 2, block 0) of `data/fn-call/fn_call_ptr_local.ll`
(`FnF4PtrLocalExamples.localM`, the frames `UBFreeOracleIndepAStepOps.opsMainAt`). -/

section Rule6
open Equiv.Whole.FnF4PtrLocalExamples (localM)

/-- The facts `selfT_fnStep_inst` uses at `pc` of `@main`: the instruction's kind, `instL4 false`
at the function's `hasAllocaL`, and `gepOkL`. -/
def mainInstFacts (pc : Nat) : Option (StepKind × Bool × Bool) := do
  let fn ← localM.funcs[2]?
  let b ← fn.blocks[0]?
  let i ← b.insts[pc]?
  pure (instKind i, Equiv.Corr.instL4 false (Equiv.Corr.hasAllocaL fn) i, gepOkL i)

/-- Instance: the `add` at pc 4 is an instruction of kind `.ops`, in `instL4 false`, and
`gepOkL`, so `InstCase`'s premise holds and every fact `instCase` derives is met. -/
theorem inst_add : mainInstFacts 4 = some (.ops, true, true) := by decide +kernel

/-- Mutation: the `load` at pc 3 is of kind `.mem`, so `InstCase` does not apply there. -/
theorem not_inst_load : mainInstFacts 3 = some (.mem, true, true) := by decide +kernel

/-- Mutation: `freeze` is of kind `.ops` but not in `instL4 false` (F4's `fr = false`), so an
F4 frame never runs it: `InstCase` at a `freeze` is vacuous. -/
theorem freeze_ops_not_L4 (ha : Bool) (t : Ty) (o : Opd) :
    instKind (.freeze t o) = .ops ∧ Equiv.Corr.instL4 false ha (.freeze t o) = false := by
  simp [instKind, Equiv.Corr.instL4]

/-- Mutation: a `getelementptr nusw` without `inbounds` reads the base's address, and is not
`gepOkL` (`NoWrapGep` excludes it). -/
theorem not_gepOk_nusw (t : Ty) (b : Opd) (is : List (Nat × Opd)) (as : AddrSpace) :
    gepOkL (.gep { nusw := true } t b is as) = false := rfl

end Rule6

end Equiv.Whole.UBFreeOracleIndepAStepOpsInst
