import Equiv.Whole.ArgvStrAvoidInst
import Equiv.Whole.UBFreeOracleIndepAExecAvoid
import Equiv.Whole.UBFreeOracleIndepAAuxGlobFnStepOps

/-!
# The L-side half of the `argv` lock: the other instructions

`OpCase` (as stated in `ArgvStrAvoid`, no restatement): `fnStep` at an instruction that is not a
`call`, an `alloca`, a `load` or a `store` (`IR/Sem/Step.lean`, the generic arm), i.e. the
arithmetic, comparisons, conversions (`ptrtoint`, `inttoptr`), `select`, `freeze`, `gep`, the
aggregate and vector operations and the floating-point ones.

* The head is `InstRel`-related and reads no `@main` `argv` level (`instRel_of`), so each operand
  is `OpdOff` (`opdOff_head`).
* The run (`ORun`) keeps the address table, keeps the records of the `argv` blocks (a `ptrtoint`
  exposes its operand's block, which is off them) and every byte, and returns a value off them.
* The new register is that value. The bound comes from `ArgvStrAvoidKeep`.

`opCase_of` reduces `OpCase` to the run premise `OpRunOff`, which `opRunOff_of_split` splits into
`OpRunOn` at four classes: `gep` (`IsGep`), `ptrtoint` and `inttoptr` (`IsCast`), proved in
`ArgvStrAvoidOpsCast`, and every other instruction (`opRunOn_rest`, proved
here). `opCase_of_cast` is `OpCase` from the three classes; `ArgvStrAvoidOpsCast.opCase` applies it.
-/

open LLVM2Lean FVM LLVM2Lean.IR

set_option autoImplicit false

namespace Equiv.Whole.ArgvStrEq

open Equiv.Corr (OpdRel InstRel CodeRel instUsesLoc opdIsLoc)
open Equiv.Whole.UBFreeOracleIndepAOps Equiv.Whole.UBFreeOracleIndepAMem FVM.SemM

/-! ## The run of an operation -/

/-- The records of the `argv` blocks are kept, and every byte is the old one or off `A` (`SKeep`
with only the `argv` blocks' records: a `ptrtoint` marks its operand's block escaped). -/
def OKeep (sb : BlockId) (mm mm' : Mem) : Prop :=
  (∀ b ∈ argvBlks sb, mm'.meta? b = mm.meta? b) ∧
    ∀ b o, mm'.byteAt b o = mm.byteAt b o ∨ ByteOff (argvBlks sb) (mm'.byteAt b o)

theorem oKeep_refl (sb : BlockId) (mm : Mem) : OKeep sb mm mm :=
  ⟨fun _ _ => rfl, fun _ _ => .inl rfl⟩

theorem OKeep.trans {sb : BlockId} {m1 m2 m3 : Mem} (h1 : OKeep sb m1 m2) (h2 : OKeep sb m2 m3) :
    OKeep sb m1 m3 := ⟨fun b hb => (h2.1 b hb).trans (h1.1 b hb), fun b o => by
  rcases h2.2 b o with e2 | n2
  · rcases h1.2 b o with e1 | n1
    · exact .inl (e2.trans e1)
    · exact .inr (e2 ▸ n1)
  · exact .inr n2⟩

/-- **A run that keeps the table and `OKeep`s the memory** (`SRun` with `OKeep`). -/
def ORun (sb : BlockId) (a : Addrs) (mm : Mem) {α : Type} (P : α → Prop) (x : M α) : Prop :=
  ∀ o s l r s₁, s.addrs = a → s.mem = mm → x.run o s = .ret l (r, s₁) →
    s₁.addrs = a ∧ OKeep sb mm s₁.mem ∧ ∀ v, r = .ok v → P v

namespace ORun
variable {sb : BlockId} {a : Addrs} {mm : Mem} {α β : Type}

theorem ofKeeps {P : α → Prop} {x : M α} (h : Keeps a mm P x) : ORun sb a mm P x :=
  fun o s l r s₁ ha hm hx =>
    let ⟨h1, h2, h3⟩ := h o s l r s₁ ha hm hx
    ⟨h1, h2 ▸ oKeep_refl _ _, h3⟩

theorem mono {P Q : α → Prop} {x : M α} (h : ORun sb a mm P x) (hPQ : ∀ v, P v → Q v) :
    ORun sb a mm Q x := fun o s l r s₁ ha hm hx =>
  let ⟨h1, h2, h3⟩ := h o s l r s₁ ha hm hx
  ⟨h1, h2, fun v hv => hPQ v (h3 v hv)⟩

theorem pure' {P : α → Prop} {v : α} (h : P v) : ORun sb a mm P (pure v : M α) :=
  ofKeeps (Keeps.pure' h)

theorem throw' {P : α → Prop} (e : Outcome) : ORun sb a mm P (throw e : M α) :=
  ofKeeps (Keeps.throw' e)

theorem bind' {P : β → Prop} {Q : α → Prop} {x : M α} {f : α → M β} (hx : ORun sb a mm Q x)
    (hf : ∀ v mm₁, OKeep sb mm mm₁ → Q v → ORun sb a mm₁ P (f v)) : ORun sb a mm P (x >>= f) := by
  intro o s l r s₂ ha hm h
  rw [SemM.run_bind] at h
  cases hxr : x.run o s with
  | div d => rw [hxr] at h; cases h
  | ret l₁ p =>
    obtain ⟨r₁, s₁⟩ := p
    rw [hxr] at h
    obtain ⟨ha₁, hm₁, hP⟩ := hx o s l₁ r₁ s₁ ha hm hxr
    cases r₁ with
    | error e =>
      simp only [T.ret_bind] at h
      obtain ⟨l₂, h₂, -⟩ := T.prepend_eq_ret h
      cases h₂
      exact ⟨ha₁, hm₁, fun _ h' => by cases h'⟩
    | ok v =>
      simp only [T.ret_bind] at h
      obtain ⟨l₂, h₂, -⟩ := T.prepend_eq_ret h
      obtain ⟨h1, h2, h3⟩ := hf v s₁.mem hm₁ (hP v rfl) o s₁ l₂ r s₂ ha₁ rfl h₂
      exact ⟨h1, hm₁.trans h2, h3⟩

theorem keeps_bind' {P : β → Prop} {Q : α → Prop} {x : M α} {f : α → M β} (hx : Keeps a mm Q x)
    (hf : ∀ v, Q v → ORun sb a mm P (f v)) : ORun sb a mm P (x >>= f) := by
  intro o s l r s₂ ha hm h
  rw [SemM.run_bind] at h
  cases hxr : x.run o s with
  | div d => rw [hxr] at h; cases h
  | ret l₁ p =>
    obtain ⟨r₁, s₁⟩ := p
    rw [hxr] at h
    obtain ⟨ha₁, hm₁, hP⟩ := hx o s l₁ r₁ s₁ ha hm hxr
    cases r₁ with
    | error e =>
      simp only [T.ret_bind] at h
      obtain ⟨l₂, h₂, -⟩ := T.prepend_eq_ret h
      cases h₂
      exact ⟨ha₁, hm₁ ▸ oKeep_refl _ _, fun _ h' => by cases h'⟩
    | ok v =>
      simp only [T.ret_bind] at h
      obtain ⟨l₂, h₂, -⟩ := T.prepend_eq_ret h
      exact hf v (hP v rfl) o s₁ l₂ r s₂ ha₁ hm₁ h₂

theorem get_bind' {P : α → Prop} {k : St → M α}
    (hk : ∀ s : St, s.addrs = a → s.mem = mm → ORun sb a mm P (k s)) :
    ORun sb a mm P (get >>= k) := by
  intro o s l r s₁ h1 h2 hx
  rw [run_bind_ok (IR.run_get o s), T.prepend_nil] at hx
  exact hk s h1 h2 o s l r s₁ h1 h2 hx

end ORun

/-- **The operation arm's run at the instructions `C`**: at an instruction `i` with `C i` of a
defined function `fn` (index `g`) that is `InstRel`-related, not a `call`, `alloca`, `load` or
`store`, whose operands are `OpdOff` and which, like every instruction of `fn`, reads no `ArgvLvl`
level, in an environment whose registers are off the `argv` blocks except the `ArgvLvl` ones (off
`sb`), the generic arm keeps the table, `OKeep`s the memory and returns a value off the `argv`
blocks. -/
def OpRunOn (C : Inst → Prop) : Prop :=
  ∀ (m : Module) (g : FnId) (fn : Func) (l : Label) (sb : BlockId) (a : Addrs) (mm : Mem)
    (ρ : Env) (i : Inst), C i → m.funcs[g]? = some fn → 1 ≤ sb → StrAddrs sb a →
    (∃ sc id ins md, InstRel m sc id ins md i) →
    (∀ op fl ft x c cs, i = .fbin op fl ft x c cs → cs = []) →
    (∀ c, i ≠ .call c) → (∀ t cw n al sd, i ≠ .alloca t cw n al sd) →
    (∀ t p al vol md atm sp, i ≠ .load t p al vol md atm sp) →
    (∀ t v p al vol atm sp, i ≠ .store t v p al vol atm sp) →
    (∀ p ∈ i.opdTys, OpdOff sb ρ p.1) →
    (∀ (l' : Label) (b : Block) (pc : Nat) (i' : Inst), fn.blocks[l']? = some b →
      b.insts[pc]? = some i' →
      ∀ lvl, ArgvLvl m g lvl → instUsesLoc lvl i' = false) →
    (∀ k v, ρ[k]? = some v → ValOff (argvBlks sb) v ∨ (ArgvLvl m g k ∧ ValOff [sb] v)) →
    ORun sb a mm (ValOff (argvBlks sb)) (haveI : Who := Who.main; (do
      let (ur, pz) ← checkInstEffect ρ i
      let w ← i.exec ρ ur ({} : SemCfg).fp (i.i2pSlice fn l) m.target
      checkCasWrite ρ i w
      poisonInits pz
      nosyncLate m i
      pure w : M Val))

/-- **The operation arm's run** (the premise of `opCase_of`): `OpRunOn` at every instruction. -/
def OpRunOff : Prop := OpRunOn fun _ => True

/-- A `getelementptr`. -/
def IsGep (i : Inst) : Prop := ∃ fl t b is as, i = .gep fl t b is as

/-- A conversion `op`. -/
def IsCast (op : CastOp) (i : Inst) : Prop := ∃ fl src dst x, i = .cast op fl src dst x

/-- **The split of `OpRunOff`**: `gep`, `ptrtoint`, `inttoptr`, and every other instruction. -/
theorem opRunOff_of_split (hg : OpRunOn IsGep) (hp : OpRunOn (IsCast .ptrtoint))
    (hi : OpRunOn (IsCast .inttoptr))
    (hr : OpRunOn fun i => ¬ IsGep i ∧ ¬ IsCast .ptrtoint i ∧ ¬ IsCast .inttoptr i) :
    OpRunOff := by
  intro m g fn l sb a mm ρ i _
  by_cases h1 : IsGep i
  · exact hg m g fn l sb a mm ρ i h1
  by_cases h2 : IsCast .ptrtoint i
  · exact hp m g fn l sb a mm ρ i h2
  by_cases h3 : IsCast .inttoptr i
  · exact hi m g fn l sb a mm ρ i h3
  exact hr m g fn l sb a mm ρ i ⟨h1, h2, h3⟩

/-! ## Values of the operations (`UBFreeOracleIndepB`'s `I.*_avoid` with `ValOff`) -/

section
variable {A : List BlockId}
open Equiv.Whole.UBFreeOracleIndepB (I.exc_bind I.exc_map I.exc_mapM)

theorem ofLanes_off (A : List BlockId) (w : Nat) (xs : List (PVal w)) : ValOff A (Val.ofLanes w xs) :=
  .vec _ fun v hv => by
    simp only [List.mem_map] at hv
    obtain ⟨x, _, rfl⟩ := hv; exact .int _ _

theorem binOp_off (A : List BlockId) {op : IBinOp} {fl : IFlags} {w : Nat} {a b v : Val}
    (h : Val.binOp (m := Except Outcome) op fl w a b = .ok v) : ValOff A v := by
  unfold Val.binOp at h
  split at h
  · obtain ⟨_, _, h⟩ := I.exc_bind h
    obtain ⟨_, _, h⟩ := I.exc_bind h
    split at h
    · obtain ⟨_, _, h⟩ := I.exc_bind h
      cases h; exact ofLanes_off A _ _
    · cases h
  · obtain ⟨_, _, h⟩ := I.exc_bind h
    obtain ⟨_, _, h⟩ := I.exc_bind h
    obtain ⟨_, _, h⟩ := I.exc_bind h
    cases h; exact .int _ _

theorem icmp_off (A : List BlockId) {p : ICmpPred} {s : Bool} {w : Nat} {a b v : Val}
    (h : Val.icmp (m := Except Outcome) p s w a b = .ok v) : ValOff A v := by
  unfold Val.icmp at h
  split at h
  · obtain ⟨_, _, h⟩ := I.exc_bind h
    obtain ⟨_, _, h⟩ := I.exc_bind h
    split at h
    · cases h; exact ofLanes_off A _ _
    · cases h
  · obtain ⟨_, _, h⟩ := I.exc_bind h
    obtain ⟨_, _, h⟩ := I.exc_bind h
    cases h; exact .int _ _

theorem cast_off (A : List BlockId) {op : CastOp} {fl : CastFlags} {w w' : Nat} {a v : Val}
    (h : Val.cast (m := Except Outcome) op fl w w' a = .ok v) : ValOff A v := by
  unfold Val.cast at h
  split at h
  · obtain ⟨_, _, h⟩ := I.exc_bind h
    cases h; exact ofLanes_off A _ _
  · obtain ⟨_, _, h⟩ := I.exc_bind h
    cases h; exact .int _ _

theorem asVec_off {v : Val} {vs : List Val} (hv : ValOff A v)
    (h : Val.asVec (m := Except Outcome) v = .ok vs) : ∀ x ∈ vs, ValOff A x := by
  cases hv <;> cases h
  assumption

theorem asAgg_off {v : Val} {vs : List Val} (hv : ValOff A v)
    (h : Val.asAgg (m := Except Outcome) v = .ok vs) : ∀ x ∈ vs, ValOff A x := by
  cases hv <;> cases h
  assumption

theorem select1_off {t : Ty} {c a b v : Val} (ha : ValOff A a) (hb : ValOff A b)
    (h : Val.select1 (m := Except Outcome) t c a b = .ok v) : ValOff A v := by
  unfold Val.select1 at h
  obtain ⟨x, _, h⟩ := I.exc_bind h
  cases h
  unfold PVal.selectWith; split
  · exact poisonOf_valOff t
  · split
    · exact ha
    · exact hb

theorem select_off {t : Ty} {c a b v : Val} (ha : ValOff A a) (hb : ValOff A b)
    (h : Val.select (m := Except Outcome) t c a b = .ok v) : ValOff A v := by
  unfold Val.select at h
  split at h
  · obtain ⟨as, has, h⟩ := I.exc_bind h
    obtain ⟨bs, hbs, h⟩ := I.exc_bind h
    split at h
    · obtain ⟨ys, hys, rfl⟩ := I.exc_map h
      refine .vec _ (I.exc_mapM _ _ ?_ hys)
      intro ⟨c, a', b'⟩ hm y hy
      have hm' := List.of_mem_zip hm
      have hm'' := List.of_mem_zip hm'.2
      exact select1_off (asVec_off ha has a' hm''.1) (asVec_off hb hbs b' hm''.2) hy
    · cases h
  · exact select1_off ha hb h

theorem extractValue_off : ∀ (is : List Nat) {a v : Val}, ValOff A a →
    Val.extractValue (m := Except Outcome) a is = .ok v → ValOff A v
  | [], a, v, ha, h => by cases h; exact ha
  | i :: is, a, v, ha, h => by
    unfold Val.extractValue at h
    obtain ⟨vs, hvs, h⟩ := I.exc_bind h
    split at h
    · rename_i e he
      exact extractValue_off is (asAgg_off ha hvs e (List.mem_of_getElem? he)) h
    · cases h

theorem set_off {vs : List Val} {i : Nat} {e : Val} (hvs : ∀ x ∈ vs, ValOff A x)
    (he : ValOff A e) : ∀ x ∈ vs.set i e, ValOff A x := fun x hx => by
  rcases List.mem_or_eq_of_mem_set hx with hx | rfl
  · exact hvs x hx
  · exact he

theorem insertValue_off : ∀ (is : List Nat) {a e v : Val}, ValOff A a → ValOff A e →
    Val.insertValue (m := Except Outcome) a e is = .ok v → ValOff A v
  | [], a, e, v, _, he, h => by cases h; exact he
  | i :: is, a, e, v, ha, he, h => by
    unfold Val.insertValue at h
    obtain ⟨vs, hvs, h⟩ := I.exc_bind h
    split at h
    · rename_i c hc
      obtain ⟨w, hw, h⟩ := I.exc_bind h
      cases h
      exact .agg _ (set_off (asAgg_off ha hvs)
        (insertValue_off is (asAgg_off ha hvs c (List.mem_of_getElem? hc)) he hw))
    · cases h

theorem extractElement_off {vt : Ty} {w : Nat} {a j v : Val} (ha : ValOff A a)
    (h : Val.extractElement (m := Except Outcome) vt w a j = .ok v) : ValOff A v := by
  unfold Val.extractElement at h
  obtain ⟨vs, hvs, h⟩ := I.exc_bind h
  obtain ⟨x, _, h⟩ := I.exc_bind h
  cases h
  cases x with
  | val i =>
    simp only [Val.extractLane]
    cases hg : vs[i.toNat]? with
    | none => exact poisonOf_valOff _
    | some y => exact asVec_off ha hvs y (List.mem_of_getElem? hg)
  | poison => exact poisonOf_valOff _

theorem insertElement_off {vt : Ty} {w : Nat} {a e j v : Val} (ha : ValOff A a)
    (he : ValOff A e)
    (h : Val.insertElement (m := Except Outcome) vt w a e j = .ok v) : ValOff A v := by
  unfold Val.insertElement at h
  obtain ⟨vs, hvs, h⟩ := I.exc_bind h
  obtain ⟨x, _, h⟩ := I.exc_bind h
  cases h
  unfold Val.insertLane; split
  · split
    · exact .vec _ (set_off (asVec_off ha hvs) he)
    · exact poisonOf_valOff _
  · exact poisonOf_valOff _

theorem shuffle_off {t : Ty} {a b v : Val} {mask : List (Option Nat)} (ha : ValOff A a)
    (hb : ValOff A b)
    (h : Val.shuffle (m := Except Outcome) t a b mask = .ok v) : ValOff A v := by
  unfold Val.shuffle at h
  obtain ⟨as, has, h⟩ := I.exc_bind h
  obtain ⟨bs, hbs, h⟩ := I.exc_bind h
  obtain ⟨ls, hls, h⟩ := I.exc_bind h
  cases h
  refine .vec _ (I.exc_mapM _ _ ?_ hls)
  intro o _ y hy
  split at hy
  · cases hy; exact poisonOf_valOff _
  · split at hy
    · next l hl =>
      cases hy
      rcases List.mem_append.mp (List.mem_of_getElem? hl) with hl | hl
      · exact asVec_off ha has _ hl
      · exact asVec_off hb hbs _ hl
    · cases hy

theorem byteOff_freezeWith (c : BitVec 8) (b : Byte) (h : ByteOff A b) : ByteOff A (b.freezeWith c) := by
  cases b <;> first | trivial | exact h

theorem bytesOff_freezeWith (o : FreezeChoice) : ∀ (k : Nat) (bs : List Byte),
    (∀ b ∈ bs, ByteOff A b) → ∀ b ∈ Bytes.freezeWith o k bs, ByteOff A b
  | _, [], _ => by simp [Bytes.freezeWith]
  | k, b :: bs, h => fun x hx => by
    simp only [Bytes.freezeWith, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact byteOff_freezeWith _ b (h b List.mem_cons_self)
    · exact bytesOff_freezeWith o (k + 1) bs (fun y hy => h y (List.mem_cons_of_mem _ hy)) x hx

mutual
/-- **`freeze` keeps a value off `A`**: a poison pointer becomes an address without provenance. -/
theorem freezeWith_off (o : FreezeChoice) (k : Nat) : ∀ v : Val, ValOff A v →
    ValOff A (v.freezeWith o k).1
  | .int .., _ => .int _ _
  | .ptr p, h => by
    cases h with
    | ptr _ hp =>
      refine .ptr _ ?_
      cases p with
      | poison => intro q hq; cases hq
      | _ => exact hp
  | .byte bs, h => by
    cases h with
    | byte _ hb => exact .byte _ (bytesOff_freezeWith o k bs hb)
  | .vec vs, h => .vec _ (freezeList_off o k vs (ValOff.vec_inv h))
  | .agg vs, h => .agg _ (freezeList_off o k vs (ValOff.agg_inv h))
  | .unit, _ => .unit
theorem freezeList_off (o : FreezeChoice) (k : Nat) : ∀ vs : List Val, (∀ v ∈ vs, ValOff A v) →
    ∀ v ∈ (Val.freezeList o k vs).1, ValOff A v
  | [], _ => by simp [Val.freezeList]
  | v :: vs, h => fun x hx => by
    simp only [Val.freezeList, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact freezeWith_off o k v (h v List.mem_cons_self)
    · exact freezeList_off o _ vs (fun y hy => h y (List.mem_cons_of_mem _ hy)) x hx
end

end

/-! ## The run at every other instruction

Each arm evaluates its operands (`keeps_opdEval_off`), computes a value that does not touch the
state (`liftExcept` of the `Except` function, or a `Quiet` floating-point step) and is off the `argv`
blocks (the `*_off` lemmas), and `provRes` a non-pointer value. `gep`, `ptrtoint` and `inttoptr` are
excluded by the class. -/

section
open Equiv.Corr (ExpInstRel)
open Equiv.Ops.AddrsKeep Equiv.Whole.UBFreeOracleIndepAAux.GlobOps
open Equiv.Ops (binOp_MG_all icmp_MG_all select_MG_all extractValue_MG insertValue_MG
  extractElement_MG insertElement_MG shuffle_MG cast_MG_all)
set_option linter.unusedSectionVars false

section
variable [Who] {a : Addrs} {mm : Mem} {α : Type}

theorem keeps_of_fixes {P : α → Prop} {x : M α} (ha : Fixes StG.addrs x) (hm : Fixes StG.mem x)
    (hr : Rets P x) : Keeps a mm P x := fun o s l r s₁ h1 h2 hx =>
  ⟨(ha.run hx).trans h1, (hm.run hx).trans h2, fun v hv => by subst hv; exact hr o s l v s₁ hx⟩

theorem keeps_of_quiet {P : α → Prop} {x : M α} (hq : Equiv.Sim.CodeSim.Quiet (H := Mem) x)
    (hr : Rets P x) : Keeps a mm P x := fun o s l r s₁ h1 h2 hx => by
  obtain ⟨r', s', hrun, ⟨t, rfl⟩, -⟩ := hq.run o s
  rw [hrun] at hx
  cases hx
  exact ⟨h1, h2, fun v hv => by subst hv; exact hr o s _ v _ hrun⟩

omit [Who] in
theorem rets_liftExcept {P : α → Prop} (e : Except Outcome α) (h : ∀ v, e = .ok v → P v) :
    Rets P (IR.liftExcept e : M α) := by
  cases e with
  | error e => simp only [liftExcept_error]; exact Rets.throw _
  | ok v => simp only [liftExcept_ok]; exact Rets.pure (h v rfl)
end

macro "rets_int" : tactic => `(tactic| repeat (first
  | exact Rets.throw _ | exact Rets.pure (ValOff.int _ _)
  | exact Rets.pure ⟨ValOff.int _ _, fun _ h => by cases h⟩
  | (refine Rets.bind fun _ => ?_) | split | dsimp only))

section
variable [Who] {A : List BlockId}

theorem rets_fbinVal (fp : FpCfg) (op : FBinOp) (fl : FFlags) (f : FTy) (x y : Val) :
    Rets (ValOff A) (fbinVal fp op fl f x y : M Val) := by unfold fbinVal; rets_int
theorem rets_fnegVal (fp : FpCfg) (fl : FFlags) (f : FTy) (x : Val) :
    Rets (ValOff A) (fnegVal fp fl f x : M Val) := by unfold fnegVal; rets_int
theorem rets_fcmpVal (p : FCmpPred) (fl : FFlags) (f : FTy) (x y : Val) :
    Rets (ValOff A) (fcmpVal p fl f x y : M Val) := by unfold fcmpVal; rets_int
theorem rets_fcastVal (fp : FpCfg) (op : FCastOp) (fl : FFlags) (nn : Bool) (src dst : Ty) (x : Val) :
    Rets (ValOff A) (fcastVal fp op fl nn src dst x : M Val) := by unfold fcastVal; rets_int
theorem rets_freezeVal {x : Val} (hx : ValOff A x) : Rets (ValOff A) (freezeVal x : M Val) := by
  unfold freezeVal
  exact Rets.bind fun _ => Rets.pure (freezeWith_off _ _ _ hx)
theorem rets_bitcastF {dfrom dto : Vellvm.Syntax.DynamicTypes.dtyp} {src dst : Ty}
    (hb : Equiv.Corr.fpBitcast dfrom dto = true) (hs : Equiv.Bridge.TyRel dfrom src)
    (hd : Equiv.Bridge.TyRel dto dst) (x : Val) :
    Rets (fun v => ValOff A v ∧ ∀ p, v ≠ .ptr p) (castVal .bitcast {} src dst x : M Val) := by
  cases hs <;> cases hd <;> simp [Equiv.Corr.fpBitcast] at hb <;>
    (simp only [castVal, bitcastVal, bitcastLanesVal, Ty.bitLanes]; rets_int)
omit [Who] in
theorem rets_mapM_all {β δ : Type} {P : β → Prop} {g : δ → M β} (hg : ∀ x, Rets P (g x)) :
    ∀ xs : List δ, Rets (fun ys : List β => ∀ y ∈ ys, P y) (xs.mapM g)
  | [] => by rw [List.mapM_nil]; exact Rets.pure fun _ h => by cases h
  | x :: xs => by
    rw [List.mapM_cons]
    exact Rets.bind_of (hg x) fun y hy => Rets.bind_of (rets_mapM_all hg xs) fun ys hys =>
      Rets.pure fun z hz => by
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hy
        · exact hys z hz

theorem rets_icmpVal (p : ICmpPred) (sg : Bool) (t : Ty) (x y : Val) :
    Rets (ValOff A) (icmpVal p sg t x y : M Val) := by
  unfold icmpVal
  split
  · exact Rets.bind fun _ => Rets.bind fun _ => Rets.bind fun _ => Rets.pure (.int _ _)
  · refine Rets.bind fun _ => Rets.bind fun _ => Rets.bind fun _ => Rets.bind fun _ => ?_
    dsimp only
    have hm := fun xs => rets_mapM_all (P := ValOff A) (g := fun x : PPtr × PPtr =>
        match x with
        | (x, y) => do
          let r ← ptrIcmp (H := Mem) p sg x y
          pure (Val.int 1 r)) (fun _ => Rets.bind fun _ => Rets.pure (.int _ _)) xs
    split
    · exact Rets.bind_of (hm _) fun _ h => Rets.pure (.vec _ h)
    · exact Rets.bind fun _ => Rets.bind_of (hm _) fun _ h => Rets.pure (.vec _ h)
  · exact (icmp_MG_all (H := Mem) _ _ _ _ _) ▸ rets_liftExcept _ fun v hv => icmp_off A hv
  · exact (icmp_MG_all (H := Mem) _ _ _ _ _) ▸ rets_liftExcept _ fun v hv => icmp_off A hv
  · exact Rets.throw _
end

theorem convTr_op {c : Vellvm.Syntax.LLVMAst.conversion_type} {op : CastOp} {fl : CastFlags}
    (h : Equiv.Corr.convTr c = some (op, fl)) :
    op = .trunc ∨ op = .zext ∨ op = .sext ∨ op = .ptrtoint ∨ op = .inttoptr := by
  unfold Equiv.Corr.convTr at h
  split at h <;> cases h <;> simp

section
variable [Who] {a : Addrs} {mm : Mem}
/-- An integer conversion (`trunc`, `zext`, `sext`) keeps the state and gives a non-pointer value
off the argv blocks. -/
theorem keeps_intCastVal (A : List BlockId) (op : CastOp) (fl : CastFlags) (src dst : Ty) (u : Val)
    (hop : op = .trunc ∨ op = .zext ∨ op = .sext) :
    Keeps a mm (fun v => ValOff A v ∧ ∀ p, v ≠ .ptr p) (castVal (H := Mem) op fl src dst u : M Val) := by
  have hc1 : ∀ w w', Keeps a mm (fun v => ValOff A v ∧ ∀ p, v ≠ .ptr p)
      (Val.cast (m := M) op fl w w' u) := fun w w' =>
    (cast_MG_all (H := Mem) op fl w w' u) ▸ Keeps.liftExcept' _ fun v hv =>
      ⟨cast_off _ hv, Equiv.Whole.UBFreeOracleIndepB.I.cast_notPtr hv⟩
  rcases hop with rfl | rfl | rfl <;>
    (simp only [castVal]; split <;> first | exact hc1 _ _ | exact Keeps.throwIllFormed' _)
end

theorem opRunOn_rest : OpRunOn fun i => ¬ IsGep i ∧ ¬ IsCast .ptrtoint i ∧ ¬ IsCast .inttoptr i := by
  intro m g fn l sb a mm ρ i ⟨_, hnp, hni⟩ _ h1 ha ⟨sc, id, ins, md, hrel⟩ hcs hnc hna hnl hns hops _ _
  letI : Who := Who.main
  refine ORun.ofKeeps ?_
  have hO : ∀ o t, (o, t) ∈ i.opdTys → Keeps a mm (ValOff (argvBlks sb)) (o.eval ρ : M Val) :=
    fun o t hp => keeps_opdEval_off h1 ha (hops (o, t) hp)
  cases hrel with
  | call => exact absurd rfl (hnc _)
  | alloca => exact absurd rfl (hna _ _ _ _ _)
  | load => exact absurd rfl (hnl _ _ _ _ _ _ _)
  | store => exact absurd rfl (hns _ _ _ _ _ _ _)
  | op he =>
  have m0 : ∀ {β : Type} (x : β) (xs : List β), x ∈ x :: xs := fun _ _ => List.mem_cons_self
  have m1 : ∀ {β : Type} (x y : β) (xs : List β), x ∈ y :: x :: xs := fun _ _ _ =>
    List.mem_cons_of_mem _ List.mem_cons_self
  have m2 : ∀ {β : Type} (x y z : β) (xs : List β), x ∈ z :: y :: x :: xs := fun _ _ _ _ =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  cases he
  all_goals simp only [checkInstEffect, checkCasWrite, poisonInits, nosyncLate, Inst.syncAtomic?, Inst.exec, pure_bind, bind_pure, bind_assoc]
  case bin | vbin =>
    exact Keeps.bind' (hO _ _ (m0 _ _)) fun va _ => Keeps.bind' (hO _ _ (m1 _ _ _)) fun vb _ =>
      (binOp_MG_all (H := Mem) _ _ _ va vb) ▸ Keeps.liftExcept' _ fun v hv => binOp_off _ hv
  case icmp =>
    exact Keeps.bind' (hO _ _ (m0 _ _)) fun va _ => Keeps.bind' (hO _ _ (m1 _ _ _)) fun vb _ =>
      keeps_of_fixes (akeeps_icmpVal _ _ _ _ _) (gkeeps_icmpVal _ _ _ _ _) (rets_icmpVal _ _ _ _ _)
  case select =>
    exact Keeps.bind' (hO _ _ (m0 _ _)) fun vc _ => Keeps.bind' (hO _ _ (m1 _ _ _)) fun va hva =>
      Keeps.bind' (hO _ _ (m2 _ _ _ _)) fun vb hvb =>
      (select_MG_all (H := Mem) _ vc va vb) ▸ Keeps.liftExcept' _ fun v hv => select_off hva hvb hv
  case freeze =>
    exact Keeps.bind' (hO _ _ (m0 _ _)) fun va hva =>
      keeps_of_fixes (akeeps_freezeVal _) (gkeeps_freezeVal _) (rets_freezeVal hva)
  case extractValue =>
    exact Keeps.bind' (hO _ _ (m0 _ _)) fun va hva =>
      (extractValue_MG (H := Mem) va _) ▸ Keeps.liftExcept' _ fun v hv => extractValue_off _ hva hv
  case insertValue =>
    exact Keeps.bind' (hO _ _ (m0 _ _)) fun va hva => Keeps.bind' (hO _ _ (m1 _ _ _)) fun ve hve =>
      (insertValue_MG (H := Mem) va ve _) ▸ Keeps.liftExcept' _ fun v hv => insertValue_off _ hva hve hv
  case extractElement =>
    exact Keeps.bind' (hO _ _ (m0 _ _)) fun va hva => Keeps.bind' (hO _ _ (m1 _ _ _)) fun vj _ =>
      (extractElement_MG (H := Mem) _ _ va vj) ▸ Keeps.liftExcept' _ fun v hv => extractElement_off hva hv
  case insertElement =>
    exact Keeps.bind' (hO _ _ (m0 _ _)) fun va hva => Keeps.bind' (hO _ _ (m1 _ _ _)) fun ve hve =>
      Keeps.bind' (hO _ _ (m2 _ _ _ _)) fun vj _ =>
      (insertElement_MG (H := Mem) _ _ va ve vj) ▸ Keeps.liftExcept' _ fun v hv => insertElement_off hva hve hv
  case shuffleVector =>
    exact Keeps.bind' (hO _ _ (m0 _ _)) fun va hva => Keeps.bind' (hO _ _ (m1 _ _ _)) fun vb hvb =>
      (shuffle_MG (H := Mem) _ va vb _) ▸ Keeps.liftExcept' _ fun v hv => shuffle_off hva hvb hv
  case gep => exact absurd ⟨_, _, _, _, _, rfl⟩ ‹¬ IsGep _›
  case fbin =>
    obtain rfl := hcs _ _ _ _ _ _ rfl
    simp only [fbinCVal_nil]
    exact Keeps.bind' (hO _ _ (m0 _ _)) fun va _ => Keeps.bind' (hO _ _ (m1 _ _ _)) fun vb _ =>
      keeps_of_quiet (Equiv.Sim.CodeSim.Quiet.fbinVal _ _ _ _ _ _) (rets_fbinVal _ _ _ _ _ _)
  case fneg =>
    exact Keeps.bind' (hO _ _ (m0 _ _)) fun va _ =>
      keeps_of_quiet (Equiv.Sim.CodeSim.Quiet.fnegVal _ _ _ _) (rets_fnegVal _ _ _ _)
  case fcmp =>
    exact Keeps.bind' (hO _ _ (m0 _ _)) fun va _ => Keeps.bind' (hO _ _ (m1 _ _ _)) fun vb _ =>
      keeps_of_quiet (Equiv.Sim.CodeSim.Quiet.fcmpVal _ _ _ _ _) (rets_fcmpVal _ _ _ _ _)
  case fpext | fptrunc | fptoi | itofp =>
    exact Keeps.bind' (hO _ _ (m0 _ _)) fun va _ =>
      keeps_of_quiet (Equiv.Sim.CodeSim.Quiet.fcastVal _ _ _ _ _ _ _) (rets_fcastVal _ _ _ _ _ _ _)
  case bitcastF =>
    exact Keeps.bind' (hO _ _ (m0 _ _)) fun va _ =>
      Keeps.bind' (keeps_of_fixes (akeeps_castVal _ _ _ _ _) (gkeeps_bitcastVal _ _ _)
        (rets_bitcastF ‹_› ‹_› ‹_› va)) fun v hv =>
      (Equiv.Sim.InstrF2.provRes_nonptr _ _ v hv.2).symm ▸ Keeps.pure' hv.1
  case cast =>
    have hop := convTr_op ‹Equiv.Corr.convTr _ = some _›
    rcases hop with hop | hop | hop | rfl | rfl
    rotate_left 3
    · exact absurd ⟨_, _, _, _, rfl⟩ hnp
    · exact absurd ⟨_, _, _, _, rfl⟩ hni
    all_goals
      subst hop
      exact Keeps.bind' (hO _ _ (m0 _ _)) fun va _ => Keeps.bind' (keeps_intCastVal _ _ _ _ _ va
        (by decide)) fun v hv =>
        (Equiv.Sim.InstrF2.provRes_nonptr _ _ v hv.2).symm ▸ Keeps.pure' hv.1

end

/-! ## The case -/

theorem headInst_some {m : Module} {fr : FnFrame} {i : Inst} (h : headInst m fr = some i) :
    ∃ fn, m.funcs[fr.fn]? = some fn ∧
      ∃ b, fn.blocks[fr.blk]? = some b ∧ b.insts[fr.pc]? = some i := by
  simp only [headInst, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨fn, hf, b, hb, hi⟩ := h
  exact ⟨fn, hf, b, hb, hi⟩

/-- **`OpCase` from the run of the operation arm.** -/
theorem opCase_of (hrun : OpRunOff) : OpCase := by
  intro m f o sb hc x hx hI ⟨fr, st, hx1, i', hhd, hnc, hna, hnl, hns⟩ l x' hm
  letI : Who := Who.main
  have hadd := strAddrs_step hc hm hI.addrs
  have hstk := strStack_step hm hI.bound hI.stack
  have hsz := size_step hm
  have h1sb := sb_pos_av hc
  have h := machineT_inl hm
  obtain ⟨c, s⟩ := x
  obtain ⟨c', s'⟩ := x'
  simp only at hx1 h hsz hadd hstk ⊢
  subst hx1
  obtain ⟨fn, hfe, b, hb, hi⟩ := headInst_some hhd
  obtain ⟨y, h1, h2⟩ := run_map_ok h
  simp only [sem] at h1
  rw [UBFreeOracleIndepAStepMem.fnStep_inst_eq hfe hb hi hnc hna] at h1
  have hfrm : CallFrame.fn fr ∈ cfgFrames (MState.exec (CallFrame.fn fr) st) :=
    List.mem_cons_self ..
  obtain ⟨hrel, hcs, -⟩ := instRel_of hc hfe hb hi
  have hops := opdOff_head hc hI.regs hfrm hfe hb hi hnc hna
  have hall : ∀ (l' : Label) (b' : Block) (pc : Nat) (i'' : Inst), fn.blocks[l']? = some b' →
      b'.insts[pc]? = some i'' →
      ∀ lvl, ArgvLvl m fr.fn lvl → instUsesLoc lvl i'' = false :=
    fun _ _ _ _ hb' hi' => (instRel_of hc hfe hb' hi').2.2
  have hr3 : ((do
      let (ur, pz) ← checkInstEffect fr.env i'
      let w ← i'.exec fr.env ur ({} : SemCfg).fp (i'.i2pSlice fn fr.blk) m.target
      checkCasWrite fr.env i' w
      poisonInits pz
      nosyncLate m i'
      pure w : M Val) >>= fun w =>
        (pure (.inl (.fn { fr with pc := fr.pc + 1, env := fr.env.push w })) : M StepRes)).run o s
      = .ret l (.ok y, s') := by
    simpa only [bind_assoc, pure_bind] using h1
  obtain ⟨_, w, s3, _, h3, h4⟩ := run_bind_ok_inv hr3
  rw [SemM.run_pure] at h4
  cases h4
  simp only [FVM.execK_inl, Sum.inl.injEq] at h2
  subst h2
  obtain ⟨-, hk3, hw⟩ := hrun m fr.fn fn fr.blk sb s.addrs s.mem fr.env i' trivial hfe h1sb hI.addrs hrel
    hcs hnc hna hnl hns hops hall (hI.regs.env fr hfrm) o s _ _ _ rfl rfl h3
  have hwo := hw w rfl
  have hB : sb + 1 < s.mem.blocks.size := hI.bound
  refine ⟨Nat.lt_of_lt_of_le hB hsz, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, hadd, hstk⟩
  · intro fr0 hfr0 k u hu'
    simp only [cfgFrames, List.mem_cons] at hfr0
    rcases hfr0 with h0 | h0
    · cases h0
      simp only at hu'
      rw [Array.getElem?_push] at hu'
      split at hu'
      · cases hu'; exact .inl hwo
      · exact hI.regs.env fr hfrm k u hu'
    · exact hI.regs.env fr0 (List.mem_cons_of_mem _ h0) k u hu'
  · intro fr0 hfr0 u hu'
    simp only [cfgFrames, List.mem_cons] at hfr0
    rcases hfr0 with h0 | h0
    · cases h0; exact hI.regs.callArgs fr hfrm u hu'
    · exact hI.regs.callArgs fr0 (List.mem_cons_of_mem _ h0) u hu'
  · intro e he
    simp only [cfgFrames, List.mem_cons, reduceCtorEq, false_or] at he
    exact hI.regs.envArgs e (List.mem_cons_of_mem _ he)
  · intro c0 st0 h0; cases h0
  · intro r0 st0 h0; cases h0
  · intro b0 o0 hb0
    rcases hk3.2 b0 o0 with e | e
    · rw [e]; exact hI.mem.frag b0 o0 hb0
    · exact e
  · intro b0 hb0 k hk
    rw [hk3.1 b0 hb0] at hk
    exact hI.mem.notEscaped b0 hb0 k hk

/-- **`OpCase` from the `gep`, `ptrtoint` and `inttoptr` runs**; every
other instruction is `opRunOn_rest`. -/
theorem opCase_of_cast (hg : OpRunOn IsGep) (hp : OpRunOn (IsCast .ptrtoint))
    (hi : OpRunOn (IsCast .inttoptr)) : OpCase :=
  opCase_of (opRunOff_of_split hg hp hi opRunOn_rest)

end Equiv.Whole.ArgvStrEq
