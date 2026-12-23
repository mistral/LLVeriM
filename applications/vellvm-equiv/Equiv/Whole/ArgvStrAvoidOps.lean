import Equiv.Whole.ArgvStrAvoidResume
import Equiv.Whole.InitPorts6
import Equiv.Whole.EntryF6PtrLow
import Equiv.Whole.MemF6InitF6NullCEval
import Equiv.Whole.UBFreeOracleIndepAOps

/-!
# The L-side half of the `argv` lock: shared helpers for the cases

Facts the case proofs of `ArgvStrAvoid` share (Term/Call/Init/Start, Op/Load/Store, Alloca/EnvStep):
* `sb_pos_av`: the string block is not the null block (`1 ≤ sb`), so `Ptr.null` is off `A`.
* `fill_valOff` / `poisonOf_valOff` / `zeroOf_valOff`: a constant fill avoids `A`; `null_off`.
* `kt_constEval_off` / `kt_constsEval_off`: a `ConstRel` constant (every constant of a `Corr`
  module) evaluates off `A` from a state whose address table avoids `A` (`AddrsOff`), and keeps
  the table off `A` (`OffPost`).
* `OpdOff` / `opdOff_of_rel` / `kt_opdEval_off` / `kt_opdEvalList_off`: an operand that is a register
  off `A` or a `ConstRel` constant evaluates off `A`; the state-triple forms (`KT`) chain in a step's
  `do` block. `opdVal_off` reads `StrAcc`'s `OpdVal` form.
* `regsOff`: the `env` clause gives `OpdOff`'s register premise at a level that is not `@main`'s
  `argv` level (`ArgvLvl`).
* `kt_frame`: a run that keeps the state (`Fixes id`) keeps a state precondition.
-/

open LLVM2Lean FVM LLVM2Lean.IR LLVM2Lean.IR.CallKept

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq

open Equiv.Corr (ZeroConst ConstRel ConstsRel VExp)

/-! ## The string block is not the null block -/

/-- **`1 ≤ sb`**: `initModule` allocates the null block first (the start state has one block). -/
theorem sb_pos_av {m : Module} {f : FnId} {o : Orc} {sb : BlockId} (hc : AvCtx m f o sb) : 1 ≤ sb := by
  obtain ⟨p, fn, l, s1, ⟨hp, hcp, -, -, -, -, hrun⟩, -, rfl, -⟩ := hc
  have hM6 := Equiv.Whole.EntryF6Ptr.modF6_of_F6 Equiv.Whole.EntryF6PtrLow.globalOkD6 hp hcp
  obtain ⟨ps, mG, mC, hG, hF, hps, hI⟩ :=
    Equiv.Ops.MemInvInitF6L.initModule_run_inv6 (Equiv.Ops.MemInvInitF6L.initFixes_of_globals hM6.globals) hrun
  obtain ⟨-, hsz, -, -⟩ := hG.blocks
  have h1 := hF.meta?_old.1
  letI : Who := Who.main
  rw [hI.blocks_eq]
  have : St.init.mem.blocks.size = 1 := rfl
  rw [this] at hsz
  exact Nat.le_trans (by rw [hsz]; exact Nat.le_add_right 1 _) h1

/-- The null pointer is off `A` once `1 ≤ sb`. -/
theorem null_off {sb : BlockId} (h : 1 ≤ sb) : Ptr.null.blk ∉ argvBlks sb := by
  show (0 : Nat) ∉ [sb, sb + 1]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  have h' : (1 : Nat) ≤ (sb : Nat) := h
  rintro (e | e)
  · subst e; exact absurd h' (by decide)
  · exact absurd e (by simp)

/-! ## Fills -/

section
variable {A : List BlockId}

mutual
/-- **A fill with a pointer leaf off `A` avoids `A`**: its byte leaves are raw or poison bytes. -/
theorem fill_valOff (l : Leaves) (hp : PPtrOff A l.ptr) : ∀ t : Ty, ValOff A (Val.fill l t)
  | .void => .unit
  | .int w => .int _ _
  | .byte w => .byte _ fun b hb => by
      cases b with
      | frag q i as =>
        exfalso
        split at hb
        · exact Equiv.Whole.UBFreeOracleIndepAOps.frag_not_ofRaw _ _ _ q i as hb
        · exact Equiv.Whole.UBFreeOracleIndepAOps.frag_not_poisons _ q i as hb
      | _ => trivial
  | .fp f => .int _ _
  | .ptr _ => .ptr _ hp
  | .vec n t => .vec _ fun v hv => by
      rw [List.eq_of_mem_replicate hv]; exact fill_valOff l hp t
  | .arr n t => .agg _ fun v hv => by
      rw [List.eq_of_mem_replicate hv]; exact fill_valOff l hp t
  | .struct _ ts => .agg _ (fillList_valOff l hp ts)
/-- List form of `fill_valOff`. -/
theorem fillList_valOff (l : Leaves) (hp : PPtrOff A l.ptr) :
    ∀ (ts : List Ty), ∀ v ∈ Val.fillList l ts, ValOff A v
  | [] => by simp [Val.fillList]
  | t :: ts => fun v hv => by
    simp only [Val.fillList, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact fill_valOff l hp t
    · exact fillList_valOff l hp ts v hv
end

/-- A poison value avoids every `A`. -/
theorem poisonOf_valOff (t : Ty) : ValOff A (Val.poisonOf t) :=
  fill_valOff ⟨fun _ => .poison, .poison⟩ trivial t

end

/-- A zero value avoids `A` when `1 ≤ sb` (its pointer leaves are null). -/
theorem zeroOf_valOff {sb : BlockId} (h : 1 ≤ sb) (t : Ty) : ValOff (argvBlks sb) (Val.zeroOf t) :=
  fill_valOff ⟨fun _ => .val 0, .val Ptr.null⟩ (null_off h) t

/-! ## Constants and operands -/

section
variable [Who] {sb : BlockId}

/-- The state precondition: the address table avoids `A` (F6). -/
abbrev AddrsOff (sb : BlockId) (s : St) : Prop := StrAddrs sb s.addrs

/-- The postcondition: the value avoids `A`, and the table still does. -/
abbrev OffPost (sb : BlockId) (v : Val) (s : St) : Prop := ValOff (argvBlks sb) v ∧ AddrsOff sb s

omit [Who] in
theorem kt_getAddrs :
    KT (AddrsOff sb) (getAddrs : M Addrs) (fun a s => a = s.addrs ∧ AddrsOff sb s) :=
  KT.of_run fun o s hs => by
    have h1 : (getAddrs : M Addrs).run o s = .ret [] (.ok s.addrs, s) := rfl
    rw [h1]; exact ⟨rfl, hs⟩

omit [Who] in
theorem kt_addrOf_off (w : String) (q : Option Ptr) (hq : ∀ p, q = some p → p.blk ∉ argvBlks sb) :
    KT (AddrsOff sb) (addrOf w q : M Val) (OffPost sb) := by
  cases q with
  | none => exact KT.throwIllFormed _
  | some p => exact KT.pure _ fun _ hs => ⟨.ptr _ (hq p rfl), hs⟩

omit [Who] in
/-- **A run that keeps the state keeps a state precondition.** -/
theorem kt_frame {α : Type} {P : St → Prop} {Q : α → St → Prop} {x : M α}
    (hf : Fixes (id : St → St) x) (h : KT P x Q) : KT P x (fun a s => Q a s ∧ P s) :=
  KT.of_run fun o s hs => by
    have k := h.run (o := o) hs
    cases hr : x.run o s with
    | div d => trivial
    | ret l p =>
      obtain ⟨r, s'⟩ := p
      rw [hr] at k
      cases r with
      | error e => trivial
      | ok a =>
        have e : id s' = id s := hf.run hr
        simp only [id] at e
        subst e
        exact ⟨k, hs⟩


omit [Who] in
/-- The int-to-fp lane bitcast returns an integer (or fails), whatever the state. -/
theorem kt_bitcastLanes_off {P : St → Prop} (w : Nat) (f : FTy) (v : Val) :
    KT P (bitcastLanesVal (.int w) (.fp f) v : M Val) (fun v _ => ValOff (argvBlks sb) v) := by
  unfold bitcastLanesVal
  simp only [Ty.bitLanes]
  refine KT.bind (R := fun _ _ => True) (KT.of_run fun _ _ _ => by split <;> trivial) fun lanes => ?_
  simp only [List.range_one, List.map_cons, List.map_nil]
  exact KT.pure _ fun _ _ => .int _ _

omit [Who] in
/-- An address-table entry read off a table that avoids `A`. -/
theorem kt_entry_off {sel : Addrs → Option Ptr} (w : String)
    (hsel : ∀ a : Addrs, StrAddrs sb a → ∀ p, sel a = some p → p.blk ∉ argvBlks sb) :
    KT (AddrsOff sb) (do addrOf w (sel (← getAddrs)) : M Val) (OffPost sb) := by
  refine KT.bind kt_getAddrs fun a => KT.intro fun s₀ ⟨ha, hs⟩ => ?_
  subst ha
  exact (kt_addrOf_off w _ (hsel _ hs)).conseq (fun s e => e ▸ hs) (fun _ _ h => h)

/-- `Const.evalList` of constants each of which evaluates off `A`. -/
theorem kt_evalList_off : ∀ (cs : List Const),
    (∀ c ∈ cs, KT (AddrsOff sb) (Const.eval c : M Val) (OffPost sb)) →
    KT (AddrsOff sb) (Const.evalList cs : M (List Val))
      (fun vs s => (∀ v ∈ vs, ValOff (argvBlks sb) v) ∧ AddrsOff sb s)
  | [], _ => by rw [Const.evalList]; exact KT.pure _ fun _ hs => ⟨by simp, hs⟩
  | c :: cs, h => by
    rw [Const.evalList]
    refine KT.bind (h c (List.mem_cons_self ..)) fun v => ?_
    refine KT.intro fun _ ⟨hv, _⟩ => ?_
    refine KT.conseq (P := AddrsOff sb) ?_ (fun s e => e ▸ ‹_›) (fun _ _ h => h)
    refine KT.bind (kt_evalList_off cs fun c' hc' => h c' (List.mem_cons_of_mem _ hc')) fun vs => ?_
    exact KT.pure _ fun _ ⟨hvs, hs⟩ => ⟨by
      intro u hu
      simp only [List.mem_cons] at hu
      rcases hu with rfl | hu
      · exact hv
      · exact hvs u hu, hs⟩

/-- A `zeroinitializer` constant evaluates off `A` (`1 ≤ sb`). -/
theorem kt_zero_off (h1 : 1 ≤ sb) {t : Ty} {c : Const} (h : ZeroConst t c) :
    KT (AddrsOff sb) (Const.eval c : M Val) (OffPost sb) := by
  cases h
  · rw [Const.eval_zero]; exact KT.pure _ fun _ hs => ⟨zeroOf_valOff h1 _, hs⟩
  · rw [Const.eval_int]; exact KT.pure _ fun _ hs => ⟨.int _ _, hs⟩
  · rw [Const.eval_null]; exact KT.pure _ fun _ hs => ⟨.ptr _ (null_off h1), hs⟩

mutual
/-- **A `ConstRel` constant evaluates off `A`** from a state whose address table avoids `A` (F6),
and keeps that table off `A`. By recursion on `ConstRel` (as `kt_constEval_noprov`). -/
theorem kt_constEval_off (h1 : 1 ≤ sb) {m : Module} : {dt : Vellvm.Syntax.DynamicTypes.dtyp} →
    {e : VExp} → {c : Const} → ConstRel m dt e c →
    KT (AddrsOff sb) (Const.eval c : M Val) (OffPost sb)
  | _, _, _, .int => by rw [Const.eval_int]; exact KT.pure _ fun _ hs => ⟨.int _ _, hs⟩
  | _, _, _, .bool => by rw [Const.eval_int]; exact KT.pure _ fun _ hs => ⟨.int _ _, hs⟩
  | _, _, _, .undef _ => by
    rw [Const.eval_undef]; exact KT.pure _ fun _ hs => ⟨poisonOf_valOff _, hs⟩
  | _, _, _, .poison _ => by
    rw [Const.eval_poison]; exact KT.pure _ fun _ hs => ⟨poisonOf_valOff _, hs⟩
  | _, _, _, .zero _ hz => kt_zero_off h1 hz
  | _, _, _, .null => by
    rw [Const.eval_null]; exact KT.pure _ fun _ hs => ⟨.ptr _ (null_off h1), hs⟩
  | _, _, _, .fp _ _ => by
    refine kt_frame (Equiv.Ops.MemInvInitF6L.constEval_fixesSt (m := m) (.fp ‹_› ‹_›)) ?_
    rw [Const.eval]; simp only [Const.eval_int, castVal, bitcastVal, provRes]
    refine KT.bind (R := fun _ _ => True) (KT.pure _ fun _ _ => trivial) fun _ => ?_
    refine KT.bind (kt_bitcastLanes_off (sb := sb) _ _ _) fun v => ?_
    exact KT.pure _ fun _ h => h
  | _, _, _, .func _ _ => by
    rw [Const.eval]
    exact kt_entry_off _ fun a ha p hp => ha.2.1 p (Array.mem_of_getElem? hp)
  | _, _, _, .global _ _ => by
    rw [Const.eval]
    exact kt_entry_off _ fun a ha p hp => ha.1 p (Array.mem_of_getElem? hp)
  | _, _, _, .decl _ _ _ => by
    rw [Const.eval]
    exact kt_entry_off _ fun a ha p hp => ha.2.2.1 p (Array.mem_of_getElem? hp)
  | _, _, _, .struct _ hs => by
    rw [Const.eval]
    exact KT.bind (kt_constsEval_off h1 hs) fun _ => KT.pure _ fun _ ⟨h, hs⟩ => ⟨.agg _ h, hs⟩
  | _, _, _, .packedStruct _ hs => by
    rw [Const.eval]
    exact KT.bind (kt_constsEval_off h1 hs) fun _ => KT.pure _ fun _ ⟨h, hs⟩ => ⟨.agg _ h, hs⟩
  | _, _, _, .array _ _ _ _ hs => by
    rw [Const.eval]
    exact KT.bind (kt_constsEval_off h1 hs) fun _ => KT.pure _ fun _ ⟨h, hs⟩ => ⟨.agg _ h, hs⟩
  | _, _, _, .cstring _ _ _ hs => by
    rw [Const.eval]
    exact KT.bind (kt_constsEval_off h1 hs) fun _ => KT.pure _ fun _ ⟨h, hs⟩ => ⟨.agg _ h, hs⟩
  | _, _, _, .vector _ _ _ hs => by
    rw [Const.eval]
    exact KT.bind (kt_constsEval_off h1 hs) fun _ => KT.pure _ fun _ ⟨h, hs⟩ => ⟨.vec _ h, hs⟩
  | _, _, _, .splat (cs := cs) _ _ _ h => by
    rw [Const.eval]
    exact KT.bind (kt_evalList_off cs fun c hc => kt_constEval_off h1 (h c hc)) fun _ =>
      KT.pure _ fun _ ⟨h, hs⟩ => ⟨.vec _ h, hs⟩
/-- List form of `kt_constEval_off` over `ConstsRel`. -/
theorem kt_constsEval_off (h1 : 1 ≤ sb) {m : Module} :
    {es : List (Vellvm.Syntax.DynamicTypes.dtyp × VExp)} → {cs : List Const} → ConstsRel m es cs →
    KT (AddrsOff sb) (Const.evalList cs : M (List Val))
      (fun vs s => (∀ v ∈ vs, ValOff (argvBlks sb) v) ∧ AddrsOff sb s)
  | _, _, .nil => by rw [Const.evalList]; exact KT.pure _ fun _ hs => ⟨by simp, hs⟩
  | _, _, .cons hc hs => by
    rw [Const.evalList]
    refine KT.bind (kt_constEval_off h1 hc) fun v => ?_
    refine KT.intro fun _ ⟨hv, _⟩ => ?_
    refine KT.conseq (P := AddrsOff sb) ?_ (fun s e => e ▸ ‹_›) (fun _ _ h => h)
    refine KT.bind (kt_constsEval_off h1 hs) fun vs => ?_
    exact KT.pure _ fun _ ⟨hvs, hs⟩ => ⟨by
      intro u hu
      simp only [List.mem_cons] at hu
      rcases hu with rfl | hu
      · exact hv
      · exact hvs u hu, hs⟩
end

end


/-! ## Operands -/

/-- **An operand that evaluates off `A`**: a register whose value (if any) avoids `A`, or a
`ConstRel` constant (every constant operand of a `Corr` module, `OpdRel.const`). -/
def OpdOff (sb : BlockId) (ρ : Env) : Opd → Prop
  | .loc lvl => ∀ v, ρ[lvl]? = some v → ValOff (argvBlks sb) v
  | .const c => ∃ (m : Module) (dt : Vellvm.Syntax.DynamicTypes.dtyp) (e : VExp), ConstRel m dt e c

/-- `OpdOff` from `OpdRel` and the register's avoidance. -/
theorem opdOff_of_rel {m : Module} {sc : Equiv.Corr.Scope} {dt : Vellvm.Syntax.DynamicTypes.dtyp}
    {e : VExp} {op : Opd} {sb : BlockId} {ρ : Env} (h : Equiv.Corr.OpdRel m sc dt e op)
    (hr : ∀ lvl, op = .loc lvl → ∀ v, ρ[lvl]? = some v → ValOff (argvBlks sb) v) : OpdOff sb ρ op := by
  cases h with
  | loc _ => exact hr _ rfl
  | const hc => exact ⟨_, _, _, hc⟩

section
variable [Who] {sb : BlockId}

/-- **An `OpdOff` operand evaluates off `A`**, keeping the address table off `A`. -/
theorem kt_opdEval_off (h1 : 1 ≤ sb) {ρ : Env} {op : Opd} (h : OpdOff sb ρ op) :
    KT (AddrsOff sb) (Opd.eval ρ op : M Val) (OffPost sb) := by
  cases op with
  | loc lvl =>
    cases hv : ρ[lvl]? with
    | none => simp only [Opd.eval, hv]; exact KT.throwIllFormed _
    | some v => rw [Opd.eval_loc hv]; exact KT.pure _ fun _ hs => ⟨h v hv, hs⟩
  | const c =>
    obtain ⟨m, dt, e, hc⟩ := h
    rw [Opd.eval_const]; exact kt_constEval_off h1 hc

/-- List form of `kt_opdEval_off` (`Opd.evalList`, a `mapM`). -/
theorem kt_opdEvalList_off (h1 : 1 ≤ sb) {ρ : Env} : ∀ {os : List Opd}, (∀ op ∈ os, OpdOff sb ρ op) →
    KT (AddrsOff sb) (Opd.evalList ρ os : M (List Val))
      (fun vs s => (∀ v ∈ vs, ValOff (argvBlks sb) v) ∧ AddrsOff sb s)
  | [], _ => by
    simp only [Opd.evalList, List.mapM_nil]; exact KT.pure _ fun _ hs => ⟨by simp, hs⟩
  | op :: os, h => by
    simp only [Opd.evalList, List.mapM_cons]
    refine KT.bind (kt_opdEval_off h1 (h op (List.mem_cons_self ..))) fun v => ?_
    refine KT.intro fun _ ⟨hv, _⟩ => ?_
    refine KT.conseq (P := AddrsOff sb) ?_ (fun s e => e ▸ ‹_›) (fun _ _ h => h)
    refine KT.bind (kt_opdEvalList_off h1 fun op' h' => h op' (List.mem_cons_of_mem _ h')) fun vs => ?_
    exact KT.pure _ fun _ ⟨hvs, hs⟩ => ⟨by
      intro u hu
      simp only [List.mem_cons] at hu
      rcases hu with rfl | hu
      · exact hv
      · exact hvs u hu, hs⟩

end

/-- **`StrAcc`'s `OpdVal` form**: a halting evaluation of an `OpdOff` operand, from a state whose
address table avoids `A`, returns a value off `A`. -/
theorem opdVal_off {sb : BlockId} (h1 : 1 ≤ sb) {o : Orc} {s : St} {ρ : Env} {op : Opd} {v : Val}
    (hv : OpdVal o s ρ op v) (hs : StrAddrs sb s.addrs) (h : OpdOff sb ρ op) :
    ValOff (argvBlks sb) v := by
  obtain ⟨l, s', hr⟩ := hv
  letI : Who := Who.main
  have k := (kt_opdEval_off h1 h).run (o := o) (s := s) hs
  rw [hr] at k
  exact k.1

/-- **F1's `env` clause at a register that is not `@main`'s `argv` level**: its value avoids `A`. -/
theorem regsOff {m : Module} {sb : BlockId} {x : MCfg} (hR : StrRegs m sb x) {fr : FnFrame}
    (hfr : .fn fr ∈ cfgFrames x.1) {lvl : Nat} (hl : ¬ ArgvLvl m fr.fn lvl) :
    ∀ v, fr.env[lvl]? = some v → ValOff (argvBlks sb) v := fun v hv =>
  (hR.env fr hfr lvl v hv).resolve_right fun h => hl h.1

end Equiv.Whole.ArgvStrEq
