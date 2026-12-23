import Equiv.Whole.UBFreeOracleIndepBInst
import Equiv.Whole.UBFreeOracleIndepAFrame

/-!
# The non-memory instruction cases of `FnStepCase`

This gives the value facts that `FnStepCase` (`UBFreeOracleIndepAReach.lean`) needs at a step that
runs one non-memory instruction, or evaluates a jump's arguments.

An instruction of `instL4 false ha` that is **not** a call, a load or a store (`alloca` is excluded
in effect: `fnStep` handles it before this arm, through `.frame`'s `invOwn4_alloca`; here its
`exec` throws, so the alloca case is vacuous) runs `checkInstEffect; Inst.exec; checkCasWrite;
poisonInits; nosyncLate`. For such a run:

* `keeps_exec`: the address table and the memory are unchanged (`Keeps`), and the result's pointer
  leaves are in `OpsBlk ρ a` blocks (a pointer leaf's block of a register, the null block `0`, or a
  global's block in the table), with no pointer without provenance (`VK false`), provided the
  registers have none (`NoNoprov`). `freeze` is excluded (`fr = false`), and casts are
  `trunc`/`zext`/`sext` only (`instL4`), so no instruction creates a pointer without provenance.
* `keeps_exec_leaf`: the same, in leaf form (`NoNoprov` and every `VPtrLeaf` in an
  `OpsBlk`).
* `keeps_exec_vOwned`: from registers that are `VOwned mm d`, the result is `VOwned mm d`, given
  that the null block and the globals' blocks are live and owned (if at all) below `d`.
* `keeps_opdEval`, `keeps_opdEvalList`, `keeps_opdEvalList_vOwned`: one operand, and a jump's
  arguments (`takeJump`).

Loads, stores and calls stay with the memory cases and `.frame`. There is no `sorry`, and
the file uses the standard axioms only. The pure-operation lemmas (`K.*_vk`) follow
`UBFreeOracleIndepBInst.lean` (`I.*_avoid`), with `VAvoid A` replaced by `VK np P`.
-/

namespace Equiv.Whole.UBFreeOracleIndepAOps
open LLVM2Lean FVM LLVM2Lean.IR FVM.SemM
open Equiv.Ops.AddrsKeep
open Equiv.Ops (binOp_MG_all icmp_MG_all select_MG_all extractValue_MG insertValue_MG extractElement_MG insertElement_MG shuffle_MG cast_MG_all)
open Equiv.Whole.UBFreeOracleIndepB (I.exc_bind I.exc_map I.exc_mapM I.cast_notPtr)
set_option autoImplicit false

def PK (np : Bool) (P : BlockId → Prop) : PPtr → Prop
  | .val q => P q.blk
  | .poison => True
  | .noprov .. => np = true

inductive VK (np : Bool) (P : BlockId → Prop) : Val → Prop
  | int (w : Nat) (v : PVal w) : VK np P (.int w v)
  | ptr (p : PPtr) : PK np P p → VK np P (.ptr p)
  | byte (bs : List Byte) : (∀ q i as, Byte.frag q i as ∈ bs → P q.blk) → VK np P (.byte bs)
  | vec (vs : List Val) : (∀ v ∈ vs, VK np P v) → VK np P (.vec vs)
  | agg (vs : List Val) : (∀ v ∈ vs, VK np P v) → VK np P (.agg vs)
  | unit : VK np P .unit

theorem frag_not_ofRaw : ∀ (k v pm : Nat) (q : Ptr) (i : Fin 8) (as : AddrSpace),
    Byte.frag q i as ∉ Bytes.ofRaw k v pm
  | 0, _, _, _, _, _ => by simp [Bytes.ofRaw]
  | k + 1, v, pm, q, i, as => by
    simp only [Bytes.ofRaw, List.mem_cons, reduceCtorEq, false_or]
    exact frag_not_ofRaw k _ _ q i as

theorem frag_not_poisons (n : Nat) (q : Ptr) (i : Fin 8) (as : AddrSpace) :
    Byte.frag q i as ∉ Byte.poisons n := by
  simp [Byte.poisons, List.mem_replicate, Byte.poison]

section
variable {np : Bool} {P : BlockId → Prop}

mutual
theorem fill_vk (l : Leaves) (hp : PK np P l.ptr) : ∀ t : Ty, VK np P (Val.fill l t)
  | .void => .unit
  | .int w => .int _ _
  | .byte w => .byte _ fun q i as h => by
      split at h
      · exact absurd h (frag_not_ofRaw _ _ _ q i as)
      · exact absurd h (frag_not_poisons _ q i as)
  | .fp f => .int _ _
  | .ptr _ => .ptr _ hp
  | .vec n t => .vec _ fun v hv => by
      rw [List.eq_of_mem_replicate hv]; exact fill_vk l hp t
  | .arr n t => .agg _ fun v hv => by
      rw [List.eq_of_mem_replicate hv]; exact fill_vk l hp t
  | .struct _ ts => .agg _ (fillList_vk l hp ts)
theorem fillList_vk (l : Leaves) (hp : PK np P l.ptr) :
    ∀ (ts : List Ty), ∀ v ∈ Val.fillList l ts, VK np P v
  | [] => by simp [Val.fillList]
  | t :: ts => fun v hv => by
    simp only [Val.fillList, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact fill_vk l hp t
    · exact fillList_vk l hp ts v hv
end

end

/-! ## Runs that keep the address table and the memory -/

/-- **`x` keeps the address table `a` and the memory `mm`, and returns a `P`**: every run of `x`
from a state with table `a` and memory `mm` that ends, with a value or an outcome, ends in a state
with the same table and memory, and a value it returns satisfies `P`. -/
def Keeps (a : Addrs) (mm : Mem) {α : Type} (P : α → Prop) (x : M α) : Prop :=
  ∀ o s l r s₁, s.addrs = a → s.mem = mm → x.run o s = .ret l (r, s₁) →
    s₁.addrs = a ∧ s₁.mem = mm ∧ ∀ v, r = .ok v → P v

namespace Keeps
variable {a : Addrs} {mm : Mem} {α β : Type}

theorem pure' {P : α → Prop} {v : α} (h : P v) : Keeps a mm P (pure v : M α) := by
  intro o s l r s₁ ha hm hx
  rw [run_pure] at hx; cases hx
  exact ⟨ha, hm, fun _ h' => by cases h'; exact h⟩

theorem throw' {P : α → Prop} (e : Outcome) : Keeps a mm P (throw e : M α) := by
  intro o s l r s₁ ha hm hx
  rw [run_throw] at hx; cases hx
  exact ⟨ha, hm, fun _ h' => by cases h'⟩

theorem bind' {P : β → Prop} {Q : α → Prop} {x : M α} {f : α → M β} (hx : Keeps a mm Q x)
    (hf : ∀ v, Q v → Keeps a mm P (f v)) : Keeps a mm P (x >>= f) := by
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
      exact hf v (hP v rfl) o s₁ l₂ r s₂ ha₁ hm₁ h₂

theorem mono {P Q : α → Prop} {x : M α} (h : Keeps a mm P x) (hPQ : ∀ v, P v → Q v) :
    Keeps a mm Q x := fun o s l r s₁ ha hm hx =>
  let ⟨h1, h2, h3⟩ := h o s l r s₁ ha hm hx
  ⟨h1, h2, fun v hv => hPQ v (h3 v hv)⟩

theorem liftExcept' {P : α → Prop} (e : Except Outcome α) (h : ∀ v, e = .ok v → P v) :
    Keeps a mm P (IR.liftExcept e : M α) := by
  cases e with
  | error e => exact throw' e
  | ok v => exact pure' (h v rfl)

theorem getAddrs' : Keeps a mm (· = a) (getAddrs : M Addrs) := by
  intro o s l r s₁ ha hm hx
  have h1 : (getAddrs : M Addrs).run o s = .ret [] (.ok s.addrs, s) := rfl
  rw [h1] at hx; cases hx
  exact ⟨ha, hm, fun _ h' => by cases h'; exact ha⟩

theorem getMem' : Keeps a mm (· = mm) (getMem : M Mem) := by
  intro o s l r s₁ ha hm hx
  rw [run_getMem] at hx; cases hx
  exact ⟨ha, hm, fun _ h' => by cases h'; exact hm⟩

theorem mapM' {Pa : α → Prop} {Pb : β → Prop} {g : α → M β}
    (hg : ∀ x, Pa x → Keeps a mm Pb (g x)) :
    ∀ xs : List α, (∀ x ∈ xs, Pa x) → Keeps a mm (fun ys => ∀ y ∈ ys, Pb y) (xs.mapM g)
  | [], _ => pure' (by simp)
  | x :: xs, h => by
    rw [List.mapM_cons]
    refine bind' (hg x (h x List.mem_cons_self)) fun y hy => ?_
    refine bind' (mapM' hg xs fun z hz => h z (List.mem_cons_of_mem _ hz)) fun ys hys => ?_
    exact pure' fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hy
      · exact hys z hz

end Keeps

/-! ## Values of the pure operations -/

section
variable {np : Bool} {P : BlockId → Prop}

theorem K.ofLanes_vk (w : Nat) (xs : List (PVal w)) : VK np P (Val.ofLanes w xs) :=
  .vec _ fun v hv => by
    simp only [List.mem_map] at hv
    obtain ⟨x, _, rfl⟩ := hv; exact .int _ _

theorem K.binOp_vk {op : IBinOp} {fl : IFlags} {w : Nat} {a b v : Val}
    (h : Val.binOp (m := Except Outcome) op fl w a b = .ok v) : VK np P v := by
  unfold Val.binOp at h
  split at h
  · obtain ⟨_, _, h⟩ := I.exc_bind h
    obtain ⟨_, _, h⟩ := I.exc_bind h
    split at h
    · obtain ⟨_, _, h⟩ := I.exc_bind h
      cases h; exact K.ofLanes_vk _ _
    · cases h
  · obtain ⟨_, _, h⟩ := I.exc_bind h
    obtain ⟨_, _, h⟩ := I.exc_bind h
    obtain ⟨_, _, h⟩ := I.exc_bind h
    cases h; exact .int _ _

theorem K.icmp_vk {p : ICmpPred} {s : Bool} {w : Nat} {a b v : Val}
    (h : Val.icmp (m := Except Outcome) p s w a b = .ok v) : VK np P v := by
  unfold Val.icmp at h
  split at h
  · obtain ⟨_, _, h⟩ := I.exc_bind h
    obtain ⟨_, _, h⟩ := I.exc_bind h
    split at h
    · cases h; exact K.ofLanes_vk _ _
    · cases h
  · obtain ⟨_, _, h⟩ := I.exc_bind h
    obtain ⟨_, _, h⟩ := I.exc_bind h
    cases h; exact .int _ _

theorem K.cast_vk {op : CastOp} {fl : CastFlags} {w w' : Nat} {a v : Val}
    (h : Val.cast (m := Except Outcome) op fl w w' a = .ok v) : VK np P v := by
  unfold Val.cast at h
  split at h
  · obtain ⟨_, _, h⟩ := I.exc_bind h
    cases h; exact K.ofLanes_vk _ _
  · obtain ⟨_, _, h⟩ := I.exc_bind h
    cases h; exact .int _ _

theorem K.poisonOf_vk (t : Ty) : VK np P (Val.poisonOf t) :=
  fill_vk ⟨fun _ => .poison, .poison⟩ (np := np) (P := P) trivial t

theorem K.asVec_vk {v : Val} {vs : List Val} (hv : VK np P v)
    (h : Val.asVec (m := Except Outcome) v = .ok vs) : ∀ x ∈ vs, VK np P x := by
  cases hv <;> cases h
  assumption

theorem K.asAgg_vk {v : Val} {vs : List Val} (hv : VK np P v)
    (h : Val.asAgg (m := Except Outcome) v = .ok vs) : ∀ x ∈ vs, VK np P x := by
  cases hv <;> cases h
  assumption

theorem K.select1_vk {t : Ty} {c a b v : Val} (ha : VK np P a) (hb : VK np P b)
    (h : Val.select1 (m := Except Outcome) t c a b = .ok v) : VK np P v := by
  unfold Val.select1 at h
  obtain ⟨x, _, h⟩ := I.exc_bind h
  cases h
  unfold PVal.selectWith; split
  · exact K.poisonOf_vk t
  · split
    · exact ha
    · exact hb

theorem K.select_vk {t : Ty} {c a b v : Val} (ha : VK np P a) (hb : VK np P b)
    (h : Val.select (m := Except Outcome) t c a b = .ok v) : VK np P v := by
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
      exact K.select1_vk (K.asVec_vk ha has a' hm''.1) (K.asVec_vk hb hbs b' hm''.2) hy
    · cases h
  · exact K.select1_vk ha hb h

theorem K.extractValue_vk : ∀ (is : List Nat) {a v : Val}, VK np P a →
    Val.extractValue (m := Except Outcome) a is = .ok v → VK np P v
  | [], a, v, ha, h => by cases h; exact ha
  | i :: is, a, v, ha, h => by
    unfold Val.extractValue at h
    obtain ⟨vs, hvs, h⟩ := I.exc_bind h
    split at h
    · rename_i e he
      exact K.extractValue_vk is (K.asAgg_vk ha hvs e (List.mem_of_getElem? he)) h
    · cases h

theorem K.set_vk {vs : List Val} {i : Nat} {e : Val} (hvs : ∀ x ∈ vs, VK np P x)
    (he : VK np P e) : ∀ x ∈ vs.set i e, VK np P x := fun x hx => by
  rcases List.mem_or_eq_of_mem_set hx with hx | rfl
  · exact hvs x hx
  · exact he

theorem K.insertValue_vk : ∀ (is : List Nat) {a e v : Val}, VK np P a → VK np P e →
    Val.insertValue (m := Except Outcome) a e is = .ok v → VK np P v
  | [], a, e, v, _, he, h => by cases h; exact he
  | i :: is, a, e, v, ha, he, h => by
    unfold Val.insertValue at h
    obtain ⟨vs, hvs, h⟩ := I.exc_bind h
    split at h
    · rename_i c hc
      obtain ⟨w, hw, h⟩ := I.exc_bind h
      cases h
      exact .agg _ (K.set_vk (K.asAgg_vk ha hvs)
        (K.insertValue_vk is (K.asAgg_vk ha hvs c (List.mem_of_getElem? hc)) he hw))
    · cases h

theorem K.extractElement_vk {vt : Ty} {w : Nat} {a j v : Val} (ha : VK np P a)
    (h : Val.extractElement (m := Except Outcome) vt w a j = .ok v) : VK np P v := by
  unfold Val.extractElement at h
  obtain ⟨vs, hvs, h⟩ := I.exc_bind h
  obtain ⟨x, _, h⟩ := I.exc_bind h
  cases h
  cases x with
  | val i =>
    simp only [Val.extractLane]
    cases hg : vs[i.toNat]? with
    | none => exact K.poisonOf_vk _
    | some y => exact K.asVec_vk ha hvs y (List.mem_of_getElem? hg)
  | poison => exact K.poisonOf_vk _

theorem K.insertElement_vk {vt : Ty} {w : Nat} {a e j v : Val} (ha : VK np P a)
    (he : VK np P e)
    (h : Val.insertElement (m := Except Outcome) vt w a e j = .ok v) : VK np P v := by
  unfold Val.insertElement at h
  obtain ⟨vs, hvs, h⟩ := I.exc_bind h
  obtain ⟨x, _, h⟩ := I.exc_bind h
  cases h
  unfold Val.insertLane; split
  · split
    · exact .vec _ (K.set_vk (K.asVec_vk ha hvs) he)
    · exact K.poisonOf_vk _
  · exact K.poisonOf_vk _

theorem K.shuffle_vk {t : Ty} {a b v : Val} {mask : List (Option Nat)} (ha : VK np P a)
    (hb : VK np P b)
    (h : Val.shuffle (m := Except Outcome) t a b mask = .ok v) : VK np P v := by
  unfold Val.shuffle at h
  obtain ⟨as, has, h⟩ := I.exc_bind h
  obtain ⟨bs, hbs, h⟩ := I.exc_bind h
  obtain ⟨ls, hls, h⟩ := I.exc_bind h
  cases h
  refine .vec _ (I.exc_mapM _ _ ?_ hls)
  intro o _ y hy
  split at hy
  · cases hy; exact K.poisonOf_vk _
  · split at hy
    · next l hl =>
      cases hy
      rcases List.mem_append.mp (List.mem_of_getElem? hl) with hl | hl
      · exact K.asVec_vk ha has _ hl
      · exact K.asVec_vk hb hbs _ hl
    · cases hy

end

/-! ## Leaves -/

section
open Equiv.Whole.UBFreeOracleIndepARoute (VPtrLeaf)
variable {np : Bool}

theorem PK.mono {P Q : BlockId → Prop} (h : ∀ b, P b → Q b) : ∀ {p : PPtr}, PK np P p → PK np Q p
  | .val _, hp => h _ hp
  | .poison, _ => trivial
  | .noprov .., hp => hp

theorem VK.mono {P Q : BlockId → Prop} (h : ∀ b, P b → Q b) {v : Val} (hv : VK np P v) :
    VK np Q v := by
  induction hv with
  | int w x => exact .int w x
  | ptr p hp => exact .ptr p (PK.mono h hp)
  | byte bs hb => exact .byte bs fun q i as hq => h _ (hb q i as hq)
  | vec vs _ ih => exact .vec vs ih
  | agg vs _ ih => exact .agg vs ih
  | unit => exact .unit

/-- A `VK` value keeps its own blocks: every `.val` leaf's block is the block of one of its
`VPtrLeaf`s. -/
theorem VK.self {P : BlockId → Prop} {v : Val} (hv : VK np P v) :
    VK np (fun b => ∃ q, VPtrLeaf q v ∧ q.blk = b) v := by
  induction hv with
  | int w x => exact .int w x
  | ptr p hp =>
    refine .ptr p ?_
    cases p with
    | val q => exact ⟨q, .ptr, rfl⟩
    | poison => trivial
    | noprov a r so st => exact hp
  | byte bs _ => exact .byte bs fun q i as hq => ⟨q, .byte bs i as hq, rfl⟩
  | vec vs _ ih =>
    exact .vec vs fun v hv' => VK.mono (fun b ⟨q, hq, hb⟩ => ⟨q, .vec vs v hv' hq, hb⟩) (ih v hv')
  | agg vs _ ih =>
    exact .agg vs fun v hv' => VK.mono (fun b ⟨q, hq, hb⟩ => ⟨q, .agg vs v hv' hq, hb⟩) (ih v hv')
  | unit => exact .unit

/-- Every `.val` pointer leaf of a `VK` value is in a `P` block. -/
theorem VK.leaf {P : BlockId → Prop} {v : Val} (hv : VK np P v) {q : Ptr} (hq : VPtrLeaf q v) :
    P q.blk := by
  induction hq with
  | ptr => cases hv with | ptr _ hp => exact hp
  | byte bs i as hb => cases hv with | byte _ h => exact h _ _ _ hb
  | vec vs w hw _ ih => cases hv with | vec _ h => exact ih (h w hw)
  | agg vs w hw _ ih => cases hv with | agg _ h => exact ih (h w hw)

end

/-- **The blocks a non-memory step may point into**: a block of a pointer leaf of a register of
`ρ`, the null block `0`, or a global's block in the address table `a`. These are the three
disjuncts of this shape. -/
def OpsBlk (ρ : Env) (a : Addrs) (b : BlockId) : Prop :=
  (∃ (lvl : Nat) (w : Val) (q : Ptr), ρ[lvl]? = some w ∧ Equiv.Whole.UBFreeOracleIndepARoute.VPtrLeaf q w ∧ q.blk = b) ∨
    b = 0 ∨ ∃ (g : Nat) (p : Ptr), a.globals[g]? = some p ∧ p.blk = b

/-- **No pointer without provenance**: `VK false` with no block condition. -/
abbrev NoNoprov (v : Val) : Prop := VK false (fun _ => True) v

/-- Every value is `VK true` with no block condition. -/
theorem vk_true : ∀ v : Val, VK true (fun _ => True) v
  | .int w x => .int w x
  | .ptr p => .ptr p (by cases p <;> trivial)
  | .byte bs => .byte bs fun _ _ _ _ => trivial
  | .vec vs => .vec vs fun v _ => vk_true v
  | .agg vs => .agg vs fun v _ => vk_true v
  | .unit => .unit

/-! ## Operands -/

section
variable [Who] {a : Addrs} {mm : Mem} {P : BlockId → Prop}

omit [Who] in
theorem Keeps.throwIllFormed' {α : Type} {Q : α → Prop} (w : String) :
    Keeps a mm Q (throwIllFormed w : M α) := Keeps.throw' _

omit [Who] in
theorem keeps_addrOf (hP : ∀ (g : Nat) (p : Ptr), a.globals[g]? = some p → P p.blk) (g : Nat) :
    Keeps a mm (VK false P) (addrOf "global" a.globals[g]? : M Val) := by
  cases hg : a.globals[g]? with
  | none => exact Keeps.throwIllFormed' _
  | some p => exact Keeps.pure' (.ptr _ (hP g p hg))

mutual
/-- **An F4 constant** (`constL4`): no pointer without provenance, and every `.val` leaf is null
or a global's address in the table `a`. -/
theorem keeps_constEval (h0 : P 0) (hP : ∀ (g : Nat) (p : Ptr), a.globals[g]? = some p → P p.blk) :
    ∀ c : Const, Equiv.Corr.constL4 c = true → Keeps a mm (VK false P) (c.eval : M Val)
  | .int w k, _ => by rw [Const.eval_int]; exact Keeps.pure' (.int _ _)
  | .null as, _ => by rw [Const.eval_null]; exact Keeps.pure' (.ptr _ h0)
  | .poison t, _ => by rw [Const.eval_poison]; exact Keeps.pure' (fill_vk ⟨fun _ => .poison, .poison⟩ (np := false) (P := P) trivial t)
  | .undef t, _ => by rw [Const.eval_undef]; exact Keeps.pure' (fill_vk ⟨fun _ => .poison, .poison⟩ (np := false) (P := P) trivial t)
  | .zero t, _ => by
    rw [Const.eval_zero]; exact Keeps.pure' (fill_vk ⟨fun _ => .val 0, .val Ptr.null⟩ h0 t)
  | .global g as, _ => by
    rw [Const.eval]
    exact Keeps.bind' Keeps.getAddrs' fun a' ha' => ha' ▸ keeps_addrOf hP g
  | .vec t cs, h => by
    simp only [Equiv.Corr.constL4, Bool.and_eq_true] at h
    rw [Const.eval]
    exact Keeps.bind' (keeps_constEvalList h0 hP cs h.2) fun vs hvs => Keeps.pure' (.vec _ hvs)
  | .arr t cs, h => by
    simp only [Equiv.Corr.constL4, Bool.and_eq_true] at h
    rw [Const.eval]
    exact Keeps.bind' (keeps_constEvalList h0 hP cs h.2) fun vs hvs => Keeps.pure' (.agg _ hvs)
  | .struct p cs, h => by
    cases p
    · simp only [Equiv.Corr.constL4] at h
      rw [Const.eval]
      exact Keeps.bind' (keeps_constEvalList h0 hP cs h) fun vs hvs => Keeps.pure' (.agg _ hvs)
    · simp [Equiv.Corr.constL4] at h
  | .func _, h | .extern _, h | .blockaddr _ _, h => by simp [Equiv.Corr.constL4] at h
  | .bin .., h | .cast .., h | .gep .., h => by simp [Equiv.Corr.constL4] at h
theorem keeps_constEvalList (h0 : P 0)
    (hP : ∀ (g : Nat) (p : Ptr), a.globals[g]? = some p → P p.blk) :
    ∀ cs : List Const, Equiv.Corr.constL4L cs = true →
      Keeps a mm (fun vs => ∀ v ∈ vs, VK false P v) (Const.evalList cs : M (List Val))
  | [], _ => by rw [Const.evalList]; exact Keeps.pure' (by simp)
  | c :: cs, h => by
    simp only [Equiv.Corr.constL4L, Bool.and_eq_true] at h
    rw [Const.evalList]
    exact Keeps.bind' (keeps_constEval h0 hP c h.1) fun v hv =>
      Keeps.bind' (keeps_constEvalList h0 hP cs h.2) fun vs hvs => Keeps.pure' fun w hw => by
        rcases List.mem_cons.mp hw with rfl | hw
        · exact hv
        · exact hvs w hw
end

/-- **An F4 operand**: a register's value, whose leaves are in the register's blocks (`OpsBlk`'s
first disjunct), or a constant. With `NoNoprov` registers, no pointer without provenance. -/
theorem keeps_opdEval {ρ : Env} (hρ : ∀ (l : Nat) (v : Val), ρ[l]? = some v → NoNoprov v) :
    ∀ o : Opd, Equiv.Corr.opdL4 o = true → Keeps a mm (VK false (OpsBlk ρ a)) (o.eval ρ : M Val)
  | .loc lvl, _ => by
    cases hv : ρ[lvl]? with
    | some v =>
      rw [Opd.eval_loc hv]
      exact Keeps.pure' (VK.mono (fun b ⟨q, hq, hb⟩ => .inl ⟨lvl, v, q, hv, hq, hb⟩)
        (VK.self (hρ lvl v hv)))
    | none =>
      simp only [Opd.eval, hv]
      exact Keeps.throwIllFormed' _
  | .const c, h => by
    rw [Opd.eval_const]
    exact keeps_constEval (.inr (.inl rfl)) (fun g p hg => .inr (.inr ⟨g, p, hg, rfl⟩)) c h

/-- **An F4 jump's arguments** (`Opd.evalList`, `takeJump`). -/
theorem keeps_opdEvalList {ρ : Env} (hρ : ∀ (l : Nat) (v : Val), ρ[l]? = some v → NoNoprov v)
    (os : List Opd) (h : os.all Equiv.Corr.opdL4 = true) :
    Keeps a mm (fun vs => ∀ v ∈ vs, VK false (OpsBlk ρ a) v) (Opd.evalList ρ os : M (List Val)) :=
  Keeps.mapM' (Pa := fun o => Equiv.Corr.opdL4 o = true) (fun o ho => keeps_opdEval hρ o ho) os
    (List.all_eq_true.mp h)

end

/-! ## `getelementptr` -/

section
variable [Who] {a : Addrs} {mm : Mem}

theorem keeps_blockSize (b : BlockId) : Keeps a mm (fun _ => True) (blockSize? b : M (Option Nat)) := by
  rw [blockSize?_mem]
  exact Keeps.bind' Keeps.getMem' fun _ _ => Keeps.pure' trivial

theorem keeps_blockAddr (b : BlockId) :
    Keeps a mm (fun _ => True) (blockAddr? b : M (Option (BitVec 64))) := by
  simp only [blockAddr?, access_fixedOf_mem, bind_assoc, pure_bind]
  exact Keeps.bind' Keeps.getMem' fun _ _ => Keeps.pure' trivial

omit [Who] in
theorem keeps_gepWalk : ∀ (t : Ty) (is : List Int),
    Keeps a mm (fun _ => True) (gepWalk t is : M (List Int))
  | _, [] => by simp only [gepWalk]; exact Keeps.pure' trivial
  | t, i :: is => by
    cases t <;> simp only [gepWalk]
    all_goals first
      | exact Keeps.throwIllFormed' _
      | exact Keeps.bind' (keeps_gepWalk _ is) fun _ _ => Keeps.pure' trivial
      | skip
    split
    · split
      · exact Keeps.bind' (keeps_gepWalk _ is) fun _ _ => Keeps.pure' trivial
      · exact Keeps.throwIllFormed' _
    · exact Keeps.throwIllFormed' _

omit [Who] in
theorem keeps_gepTerms (t : Ty) (is : List Int) :
    Keeps a mm (fun _ => True) (gepTerms t is : M (List Int)) := by
  cases is with
  | nil => exact Keeps.pure' trivial
  | cons i is => exact Keeps.bind' (keeps_gepWalk _ is) fun _ _ => Keeps.pure' trivial

/-- **`getelementptr`** (`Sem/Gep.lean:140`): from a base with provenance (or poison), the result
is poison or a pointer into the base's block. -/
theorem keeps_gep {P : BlockId → Prop} (fl : GepFlags) (t : Ty) {p : PPtr} (hp : PK false P p)
    (idxs : List ((w : Nat) × PVal w)) (as : AddrSpace) :
    Keeps a mm (PK false P) (gep fl t p idxs as : M PPtr) := by
  unfold gep
  split
  case h_2 => exact Keeps.pure' trivial
  dsimp only
  split
  · exact Keeps.pure' trivial
  split
  · exact Keeps.pure' trivial
  refine Keeps.bind' (keeps_gepTerms _ _) fun ts _ => ?_
  refine Keeps.bind' (keeps_gepTerms _ _) fun us _ => ?_
  split
  · exact Keeps.pure' trivial
  rcases p with q | ⟨a, r, sole, st⟩ | _
  rotate_right
  · exact Keeps.pure' trivial
  rotate_right
  · exact absurd hp (by simp [PK])
  all_goals dsimp only
  all_goals
    repeat' first
      | exact Keeps.pure' trivial
      | exact Keeps.pure' (show PK false P (.val { q with off := _ }) from hp)
      | exact Keeps.throw' _
      | refine Keeps.bind' (Keeps.throw' _) fun _ _ => ?_
      | refine Keeps.bind' (keeps_blockSize _) fun _ _ => ?_
      | refine Keeps.bind' (keeps_blockAddr _) fun _ _ => ?_
      | split

end

/-! ## One non-memory instruction -/

section
variable [Who] {a : Addrs} {mm : Mem}

omit [Who] in
theorem keeps_asPtr {P : BlockId → Prop} {v : Val} (hv : VK false P v) :
    Keeps a mm (PK false P) (v.asPtr : M PPtr) := by
  cases hv with
  | ptr p hp => exact Keeps.pure' hp
  | _ => exact Keeps.throw' _

/-- **One non-memory instruction of F4** (`instL4 false ha i`; not a call, a load or a store) keeps
the address table and the memory, and its value has no pointer without provenance and every
pointer leaf in a block of `OpsBlk ρ a`: a register's leaf block, the null block `0`, or a global's
block of the table. The registers have no pointer without provenance (`NoNoprov`). -/
theorem keeps_exec (cfg : SemCfg) (m : Module) (ha : Bool) (fn : Func) (l : Label) (ρ : Env)
    (i : Inst) (hi : Equiv.Corr.instL4 false ha i = true) (hc : ∀ c, i ≠ .call c)
    (hld : ∀ t p al vol md atm sp, i ≠ .load t p al vol md atm sp)
    (hst : ∀ t v p al vol atm sp, i ≠ .store t v p al vol atm sp)
    (hρ : ∀ (l : Nat) (v : Val), ρ[l]? = some v → NoNoprov v) :
    Keeps a mm (VK false (OpsBlk ρ a)) (do
        let (ur, pz) ← checkInstEffect ρ i
        let v ← i.exec ρ ur cfg.fp (i.i2pSlice fn l) m.target
        checkCasWrite ρ i v
        poisonInits pz
        nosyncLate m i
        pure v : M Val) := by
  have hO := keeps_opdEval (a := a) (mm := mm) hρ
  cases i with
  | bin op fl w x y =>
    simp only [Equiv.Corr.instL4, Bool.and_eq_true] at hi
    simp only [checkInstEffect, checkCasWrite, poisonInits, nosyncLate, Inst.syncAtomic?, Inst.exec, pure_bind, bind_pure, bind_assoc]
    exact Keeps.bind' (hO x hi.1) fun va _ => Keeps.bind' (hO y hi.2) fun vb _ =>
      (binOp_MG_all (H := Mem) op fl w va vb) ▸ Keeps.liftExcept' _ fun v hv => K.binOp_vk hv
  | icmp p sg t x y =>
    simp only [Equiv.Corr.instL4, Bool.and_eq_true] at hi
    obtain ⟨⟨ht, hx⟩, hy⟩ := hi
    simp only [checkInstEffect, checkCasWrite, poisonInits, nosyncLate, Inst.syncAtomic?, Inst.exec, pure_bind, bind_pure, bind_assoc]
    obtain ⟨w, hw⟩ : ∃ w, ∀ x y : Val, icmpVal (H := Mem) p sg t x y = Val.icmp p sg w x y := by
      cases t with
      | int w => exact ⟨w, fun _ _ => rfl⟩
      | vec n e =>
        cases e with
        | int w => exact ⟨w, fun _ _ => rfl⟩
        | _ => simp [Equiv.Corr.intOrVecL, Equiv.Corr.intTyL, Equiv.Corr.vecIntL] at ht
      | _ => simp [Equiv.Corr.intOrVecL, Equiv.Corr.intTyL, Equiv.Corr.vecIntL] at ht
    exact Keeps.bind' (hO x hx) fun va _ => Keeps.bind' (hO y hy) fun vb _ =>
      (hw va vb).symm ▸ (icmp_MG_all (H := Mem) p sg w va vb) ▸
        Keeps.liftExcept' _ fun v hv => K.icmp_vk hv
  | select ct t c x y =>
    simp only [Equiv.Corr.instL4, Bool.and_eq_true] at hi
    obtain ⟨⟨⟨⟨_, _⟩, hc'⟩, hx⟩, hy⟩ := hi
    simp only [checkInstEffect, checkCasWrite, poisonInits, nosyncLate, Inst.syncAtomic?, Inst.exec, pure_bind, bind_pure, bind_assoc]
    exact Keeps.bind' (hO c hc') fun vc _ => Keeps.bind' (hO x hx) fun va hva =>
      Keeps.bind' (hO y hy) fun vb hvb =>
      (select_MG_all (H := Mem) t vc va vb) ▸ Keeps.liftExcept' _ fun v hv => K.select_vk hva hvb hv
  | extractValue t x is =>
    simp only [Equiv.Corr.instL4, Bool.and_eq_true] at hi
    simp only [checkInstEffect, checkCasWrite, poisonInits, nosyncLate, Inst.syncAtomic?, Inst.exec, pure_bind, bind_pure, bind_assoc]
    exact Keeps.bind' (hO x hi.2) fun va hva =>
      (extractValue_MG (H := Mem) va is) ▸ Keeps.liftExcept' _ fun v hv => K.extractValue_vk is hva hv
  | insertValue t x et e is =>
    simp only [Equiv.Corr.instL4, Bool.and_eq_true] at hi
    obtain ⟨⟨⟨_, hx⟩, _⟩, he⟩ := hi
    simp only [checkInstEffect, checkCasWrite, poisonInits, nosyncLate, Inst.syncAtomic?, Inst.exec, pure_bind, bind_pure, bind_assoc]
    exact Keeps.bind' (hO x hx) fun va hva => Keeps.bind' (hO e he) fun ve hve =>
      (insertValue_MG (H := Mem) va ve is) ▸ Keeps.liftExcept' _ fun v hv => K.insertValue_vk is hva hve hv
  | extractElement t x iw j =>
    simp only [Equiv.Corr.instL4, Bool.and_eq_true] at hi
    obtain ⟨⟨_, hx⟩, hj⟩ := hi
    simp only [checkInstEffect, checkCasWrite, poisonInits, nosyncLate, Inst.syncAtomic?, Inst.exec, pure_bind, bind_pure, bind_assoc]
    exact Keeps.bind' (hO x hx) fun va hva => Keeps.bind' (hO j hj) fun vj _ =>
      (extractElement_MG (H := Mem) t iw va vj) ▸ Keeps.liftExcept' _ fun v hv => K.extractElement_vk hva hv
  | insertElement t x e iw j =>
    simp only [Equiv.Corr.instL4, Bool.and_eq_true] at hi
    obtain ⟨⟨⟨_, hx⟩, he⟩, hj⟩ := hi
    simp only [checkInstEffect, checkCasWrite, poisonInits, nosyncLate, Inst.syncAtomic?, Inst.exec, pure_bind, bind_pure, bind_assoc]
    exact Keeps.bind' (hO x hx) fun va hva => Keeps.bind' (hO e he) fun ve hve =>
      Keeps.bind' (hO j hj) fun vj _ =>
      (insertElement_MG (H := Mem) t iw va ve vj) ▸ Keeps.liftExcept' _ fun v hv => K.insertElement_vk hva hve hv
  | shuffleVector t x y mask =>
    simp only [Equiv.Corr.instL4, Bool.and_eq_true] at hi
    obtain ⟨⟨_, hx⟩, hy⟩ := hi
    simp only [checkInstEffect, checkCasWrite, poisonInits, nosyncLate, Inst.syncAtomic?, Inst.exec, pure_bind, bind_pure, bind_assoc]
    exact Keeps.bind' (hO x hx) fun va hva => Keeps.bind' (hO y hy) fun vb hvb =>
      (shuffle_MG (H := Mem) t.vecElt va vb mask) ▸ Keeps.liftExcept' _ fun v hv => K.shuffle_vk hva hvb hv
  | cast op fl src dst x =>
    simp only [Equiv.Corr.instL4, Bool.and_eq_true, decide_eq_true_eq] at hi
    obtain ⟨⟨⟨hop, hs⟩, hd'⟩, hx⟩ := hi
    simp only [checkInstEffect, checkCasWrite, poisonInits, nosyncLate, Inst.syncAtomic?, Inst.exec, pure_bind, bind_pure, bind_assoc]
    have hpr : ∀ v : Val, (∀ p, v ≠ .ptr p) →
        provRes (H := Mem) ρ (Inst.i2pSlice fn l (.cast op fl src dst x)) v = pure v := by
      intro v hv
      unfold provRes
      split
      · rfl
      · exact absurd rfl (hv _)
      · rfl
    have hcv : ∀ u : Val, Keeps a mm (fun v => VK false (OpsBlk ρ a) v ∧ ∀ p, v ≠ .ptr p)
        (castVal (H := Mem) op fl src dst u : M Val) := by
      intro u
      have hc1 : ∀ w w', Keeps a mm (fun v => VK false (OpsBlk ρ a) v ∧ ∀ p, v ≠ .ptr p)
          (Val.cast (m := M) op fl w w' u) := fun w w' =>
        (cast_MG_all (H := Mem) op fl w w' u) ▸ Keeps.liftExcept' _ fun v hv =>
          ⟨K.cast_vk hv, I.cast_notPtr hv⟩
      rcases hop with rfl | rfl | rfl <;> (simp only [castVal]; split) <;>
        first | exact hc1 _ _ | exact Keeps.throw' _
    exact Keeps.bind' (hO x hx) fun va _ => Keeps.bind' (hcv va) fun v hv =>
      (hpr v hv.2).symm ▸ Keeps.pure' hv.1
  | call c => exact absurd rfl (hc c)
  | alloca t cw cnt al sd =>
    simp only [checkInstEffect, checkCasWrite, poisonInits, nosyncLate, Inst.syncAtomic?, Inst.exec, pure_bind, bind_pure]
    exact Keeps.throw' _
  | load t p al vol md atm sp => exact absurd rfl (hld t p al vol md atm sp)
  | store t v p al vol atm sp => exact absurd rfl (hst t v p al vol atm sp)
  | gep fl t b is as =>
    simp only [Equiv.Corr.instL4, Bool.and_eq_true] at hi
    obtain ⟨⟨⟨_, hb⟩, his⟩, _⟩ := hi
    simp only [checkInstEffect, checkCasWrite, poisonInits, nosyncLate, Inst.syncAtomic?, Inst.exec,
      pure_bind, bind_assoc]
    refine Keeps.bind' (hO b hb) fun v hv => Keeps.bind' (keeps_asPtr hv) fun q hq => ?_
    refine Keeps.bind' (Keeps.mapM' (Pa := fun x : Nat × Opd => Equiv.Corr.opdL4 x.2 = true)
      (Pb := fun _ => True) (fun x hx => Keeps.bind' (hO x.2 hx) fun w _ =>
        Keeps.bind' (Q := fun _ => True) ?_ fun _ _ => Keeps.pure' trivial) is
      (fun x h => List.all_eq_true.mp his x h)) fun xs _ => ?_
    · unfold Val.asInt; split
      · split
        · exact Keeps.pure' trivial
        · exact Keeps.throw' _
      · exact Keeps.throw' _
    · exact Keeps.bind' (keeps_gep fl t hq xs as) fun r hr => Keeps.pure' (.ptr _ hr)
  | _ => simp [Equiv.Corr.instL4] at hi

end

/-! ## Ownership of the result -/

section
open Equiv.Whole.UBFreeOracleIndepARoute (VPtrLeaf VLive VOwned)
open Equiv.Whole.UBFreeOracleIndepAFrame (BlkLive FrameOwns)

/-- A live value (`VLive`) has no pointer without provenance. -/
theorem noNoprov_of_vLive {mm : Mem} {v : Val} (h : VLive mm v) : NoNoprov v := by
  induction h with
  | int w x => exact .int w x
  | ptr q _ => exact .ptr _ trivial
  | poison => exact .ptr _ trivial
  | byte bs _ => exact .byte bs fun _ _ _ _ => trivial
  | vec vs _ ih => exact .vec vs ih
  | agg vs _ ih => exact .agg vs ih
  | unit => exact .unit

/-- A value with no pointer without provenance whose leaf blocks are live is live. -/
theorem vLive_of_vk {mm : Mem} {P : BlockId → Prop} (hP : ∀ b, P b → BlkLive mm b) {v : Val}
    (hv : VK false P v) : VLive mm v := by
  induction hv with
  | int w x => exact .int w x
  | ptr p hp =>
    cases p with
    | val q => exact .ptr q (hP _ hp)
    | poison => exact .poison
    | noprov _ _ _ _ => exact absurd hp (by simp [PK])
  | byte bs hb =>
    refine .byte bs fun x hx => ?_
    cases x with
    | frag q i as => exact hP _ (hb q i as hx)
    | _ => trivial
  | vec vs _ ih => exact .vec vs ih
  | agg vs _ ih => exact .agg vs ih
  | unit => exact .unit

/-- **The result of a non-memory step is owned at the frame's depth** (`VOwned mm d`), when every
register is, and the null block and the globals' blocks of the table are live and owned (if at
all) below `d` (no memory frame owns them). -/
theorem vOwned_of_opsBlk {mm : Mem} {d : Nat} {ρ : Env} {a : Addrs} {v : Val}
    (hv : VK false (OpsBlk ρ a) v) (hρ : ∀ (l : Nat) (w : Val), ρ[l]? = some w → VOwned mm d w)
    (hG : ∀ b : BlockId, (b = 0 ∨ ∃ (g : Nat) (p : Ptr), a.globals[g]? = some p ∧ p.blk = b) →
      BlkLive mm b ∧ ∀ i, FrameOwns mm i b → i < d) :
    VOwned mm d v := by
  have hown : ∀ b, OpsBlk ρ a b → BlkLive mm b ∧ ∀ i, FrameOwns mm i b → i < d := by
    rintro b (⟨l, w, q, hw, hq, rfl⟩ | hb)
    · exact ⟨Equiv.Whole.UBFreeOracleIndepAFrame.blkLive_of_leaf (hρ l w hw).1 hq,
        fun i ⟨fr, h1, h2⟩ => (hρ l w hw).2 q hq i fr h1 h2⟩
    · exact hG b hb
  exact ⟨vLive_of_vk (fun b hb => (hown b hb).1) hv,
    fun q hq i fr h1 h2 => (hown q.blk (VK.leaf hv hq)).2 i ⟨fr, h1, h2⟩⟩

variable [Who] {a : Addrs} {mm : Mem}

/-- **`keeps_exec` in leaf form**: every pointer leaf of the result is
in a register's leaf block, the null block, or a global's block of the table; and the result has no
pointer without provenance. -/
theorem keeps_exec_leaf (cfg : SemCfg) (m : Module) (ha : Bool) (fn : Func) (l : Label) (ρ : Env)
    (i : Inst) (hi : Equiv.Corr.instL4 false ha i = true) (hc : ∀ c, i ≠ .call c)
    (hld : ∀ t p al vol md atm sp, i ≠ .load t p al vol md atm sp)
    (hst : ∀ t v p al vol atm sp, i ≠ .store t v p al vol atm sp)
    (hρ : ∀ (l : Nat) (v : Val), ρ[l]? = some v → NoNoprov v) :
    Keeps a mm (fun v => NoNoprov v ∧ ∀ q, VPtrLeaf q v → OpsBlk ρ a q.blk) (do
        let (ur, pz) ← checkInstEffect ρ i
        let v ← i.exec ρ ur cfg.fp (i.i2pSlice fn l) m.target
        checkCasWrite ρ i v
        poisonInits pz
        nosyncLate m i
        pure v : M Val) :=
  (keeps_exec cfg m ha fn l ρ i hi hc hld hst hρ).mono fun _ hv =>
    ⟨VK.mono (fun _ _ => trivial) hv, fun _ hq => VK.leaf hv hq⟩

/-- **`keeps_exec` with ownership**: from registers owned at depth `d`, the result is owned at
depth `d`, under `vOwned_of_opsBlk`'s condition on the null and global blocks. -/
theorem keeps_exec_vOwned (cfg : SemCfg) (m : Module) (ha : Bool) (fn : Func) (l : Label)
    (ρ : Env) (i : Inst) (hi : Equiv.Corr.instL4 false ha i = true) (hc : ∀ c, i ≠ .call c)
    (hld : ∀ t p al vol md atm sp, i ≠ .load t p al vol md atm sp)
    (hst : ∀ t v p al vol atm sp, i ≠ .store t v p al vol atm sp) {d : Nat}
    (hρ : ∀ (l : Nat) (w : Val), ρ[l]? = some w → VOwned mm d w)
    (hG : ∀ b : BlockId, (b = 0 ∨ ∃ (g : Nat) (p : Ptr), a.globals[g]? = some p ∧ p.blk = b) →
      BlkLive mm b ∧ ∀ i, FrameOwns mm i b → i < d) :
    Keeps a mm (VOwned mm d) (do
        let (ur, pz) ← checkInstEffect ρ i
        let v ← i.exec ρ ur cfg.fp (i.i2pSlice fn l) m.target
        checkCasWrite ρ i v
        poisonInits pz
        nosyncLate m i
        pure v : M Val) :=
  (keeps_exec cfg m ha fn l ρ i hi hc hld hst fun l w hw => noNoprov_of_vLive (hρ l w hw).1).mono
    fun _ hv => vOwned_of_opsBlk hv hρ hG

/-- **One operand with ownership** (`condBr`/`switch`'s condition, `ret`'s operand): from
registers owned at depth `d`, an F4 operand's value is owned at depth `d`, under
`vOwned_of_opsBlk`'s condition on the null and global blocks. -/
theorem keeps_opdEval_vOwned {ρ : Env} {d : Nat}
    (hρ : ∀ (l : Nat) (w : Val), ρ[l]? = some w → VOwned mm d w)
    (hG : ∀ b : BlockId, (b = 0 ∨ ∃ (g : Nat) (p : Ptr), a.globals[g]? = some p ∧ p.blk = b) →
      BlkLive mm b ∧ ∀ i, FrameOwns mm i b → i < d)
    (o : Opd) (h : Equiv.Corr.opdL4 o = true) :
    Keeps a mm (VOwned mm d) (o.eval ρ : M Val) :=
  (keeps_opdEval (fun l w hw => noNoprov_of_vLive (hρ l w hw).1) o h).mono
    fun _ hv => vOwned_of_opsBlk hv hρ hG

/-- **A jump's arguments** (`Opd.evalList`, `takeJump`) **are owned** at depth `d`. -/
theorem keeps_opdEvalList_vOwned {ρ : Env} {d : Nat}
    (hρ : ∀ (l : Nat) (w : Val), ρ[l]? = some w → VOwned mm d w)
    (hG : ∀ b : BlockId, (b = 0 ∨ ∃ (g : Nat) (p : Ptr), a.globals[g]? = some p ∧ p.blk = b) →
      BlkLive mm b ∧ ∀ i, FrameOwns mm i b → i < d)
    (os : List Opd) (h : os.all Equiv.Corr.opdL4 = true) :
    Keeps a mm (fun vs => ∀ v ∈ vs, VOwned mm d v) (Opd.evalList ρ os : M (List Val)) :=
  (keeps_opdEvalList (fun l w hw => noNoprov_of_vLive (hρ l w hw).1) os h).mono
    fun _ hvs v hv => vOwned_of_opsBlk (hvs v hv) hρ hG

end

/-! ## Rule-6 examples (instructions §6) -/

section
open Equiv.Whole.UBFreeOracleIndepARoute (VPtrLeaf)

/-- **Instance**: a register holding a pointer into block `7` (a local's alloca) makes block `7` an
`OpsBlk`, so a `select`/`gep` result pointing there is allowed. -/
example : OpsBlk #[.ptr (.val ⟨7, 0, []⟩)] {} 7 :=
  .inl ⟨0, _, ⟨7, 0, []⟩, rfl, .ptr, rfl⟩

/-- **Instance**: a global's block of the table is an `OpsBlk`. -/
example : OpsBlk #[] { globals := #[⟨3, 0, []⟩] } 3 := .inr (.inr ⟨0, _, rfl, rfl⟩)

/-- **Mutation**: with no register pointing there, a block that is not `0` and not a global's of
the table is not an `OpsBlk` (a result pointing there is ruled out). -/
example : ¬ OpsBlk #[.int 8 (.val 1)] { globals := #[⟨3, 0, []⟩] } 5 := by
  rintro (⟨l, w, q, hw, hq, -⟩ | h | ⟨g, p, hg, hp⟩)
  · rcases l with _ | l
    · cases hw; cases hq
    · simp at hw
  · cases h
  · rcases g with _ | g
    · cases hg; cases hp
    · simp at hg

/-- **Mutation**: a pointer without provenance is not `NoNoprov`; `keeps_exec` needs `NoNoprov`
registers because an operand returns its register's value unchanged. -/
example (x : BitVec 64) : ¬ NoNoprov (.ptr (.noprov x none false none)) := by
  intro h; cases h with | ptr _ hp => exact absurd hp (by simp [PK])

/-- **Mutation**: `freeze` is not an instruction of `instL4 false` (it could turn poison into a
pointer without provenance), so `keeps_exec` does not cover it. -/
example (ha : Bool) (t : Ty) (o : Opd) : Equiv.Corr.instL4 false ha (.freeze t o) = false := by
  simp [Equiv.Corr.instL4]

end

end Equiv.Whole.UBFreeOracleIndepAOps

