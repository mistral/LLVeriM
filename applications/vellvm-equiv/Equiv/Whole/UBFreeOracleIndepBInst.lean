import Equiv.Whole.UBFreeOracleIndepBShares
import Equiv.Whole.UBFreeOracleIndepBAddrs
import Equiv.Whole.UBFreeOracleIndepBMemOps
import Equiv.Ops.AddrsKeep
import Equiv.Ops.Vector
import Equiv.Ops.Agg
import Equiv.Ops.VectorElt
import Equiv.Ops.CmpConv
import Equiv.Sim.InstrF3LoadGep

/-!
# Oracle independence (B), M3 share I: non-call instructions

Proof of the statement fixed in `UBFreeOracleIndepBShares`:
`inst_ok : LoadLeafStmt → StoreLeafStmt → InstStmt`. One step of an F4 non-call
instruction (`instL4`, `gepOkL`), with registers that avoid the argv blocks `A`, keeps
`MemJ A ∧ AddrsA A` on two renamed states, gives the same outcome on both, and its value avoids `A`:

* arithmetic, comparisons, casts, `select` and the aggregate and vector operations are pure in the
  operands (the `*_MG` lemmas of `Equiv.Ops`); their values avoid `A` because the operands do,
  and an F4 cast yields no pointer (so `provRes` is `pure`);
* `alloca` throws in `Inst.exec` (it runs at the frame step, `allocaStep`);
* `load` and `store`: the effect check (`checkRead`/`checkWrite`) is blind to the layout, and the
  access itself goes through share H's leaves (`LoadLeafStmt`/`StoreLeafStmt`), which are
  premises; the value loaded avoids `A` (`LoadLeafStmt`) and has no pointer at a memory type of
  F4 (`NoPtrTop`), so its poison metadata is applied by `pure`;
* `getelementptr`: the result is poison, an address without provenance, or the base's block at
  another offset. Its only memory read is `blockSize?`, a block's size, which blinding keeps
  (`I.aa_blockSize`); `gepOkL` excludes the `nusw`/`nuw`-only path that reads the block's address
  (`blockAddr?`).
-/

namespace Equiv.Whole.UBFreeOracleIndepB
open LLVM2Lean FVM LLVM2Lean.IR FVM.SemM
open Equiv.Ops.AddrsKeep
open Equiv.Ops (binOp_MG_all icmp_MG_all cast_MG_all select_MG_all extractValue_MG insertValue_MG
  extractElement_MG insertElement_MG shuffle_MG icmpVal_int)
set_option autoImplicit false

/-! ## Block records under blinding -/

private theorem I.recEscaped_blind (m : Mem) (b : BlockId) :
    recEscaped (Mem.blind m).meta? b = recEscaped m.meta? b := by
  simp only [recEscaped, Mem.blind, Mem.meta?, Array.getElem?_map]
  cases m.blocks[b]? <;> rfl

private theorem I.meta?_blind (m : Mem) (b : BlockId) :
    (Mem.blind m).meta? b = (m.meta? b).map BlockMeta.blind := by
  simp only [Mem.blind, Mem.meta?, Array.getElem?_map]

private theorem I.rootSets_blind (s : St) (q : Ptr) : (St.blind s).rootSets q = s.rootSets q := by
  show rootSetsIn s.envHeld (Mem.blind s.mem).meta? q = rootSetsIn s.envHeld s.mem.meta? q
  have h1 : ∀ held b, heldIn held (Mem.blind s.mem).meta? b = heldIn held s.mem.meta? b := by
    intro held b; simp only [heldIn, I.recEscaped_blind]
  simp only [rootSetsIn, h1]

-- `accessCheck` is `accessCheckIn` (the former body), read through `StG.errnoView` at
-- the `errno` object's block (`IR/Sem/State.lean:1931-1960`).
private theorem I.accessCheckIn_blind (s : St) (b : BlockId) (x : Nat) (cands : List (List Root))
    (n : Nat) (w mk : Bool) :
    accessCheckIn (St.blind s) b x cands n w mk =
      (accessCheckIn s b x cands n w mk).map (Option.map fun t => (BlockMeta.blind t.1, t.2)) := by
  simp only [accessCheckIn, St.liveActsFor_eq, HeapReg.recsOf_mem, HeapReg.since_mem]
  rw [show (St.blind s).mem = Mem.blind s.mem from rfl, I.meta?_blind,
    show (St.blind s).acts = s.acts from rfl]
  cases cands.findSome? (rootsForbid s.acts · x n w) with
  | some why => rfl
  | none =>
    cases s.mem.meta? b with
    | none => rfl
    | some k =>
      simp only [Option.map_some]
      have h1 : ∀ (a : Act) bs, a.forbids Mem.since bs b (BlockMeta.blind k) w =
          a.forbids Mem.since bs b k w := fun _ _ => rfl
      simp only [h1]
      split
      · rfl
      · split
        · rfl
        · cases Act.accessAll b cands x n w mk s.acts <;> rfl

/-- Blinding keeps which block is the `errno` object: the address table and the block's kind. -/
private theorem I.errnoAt_blind (s : St) (b : BlockId) : (St.blind s).errnoAt b = s.errnoAt b := by
  simp only [StG.errnoAt, HeapReg.recsOf_mem]
  rw [show (St.blind s).mem = Mem.blind s.mem from rfl, I.meta?_blind,
    show (St.blind s).addrs = s.addrs from rfl]
  cases s.mem.meta? b <;> rfl

private theorem I.accessCheck_blind (s : St) (b : BlockId) (x : Nat) (cands : List (List Root))
    (n : Nat) (w mk : Bool) :
    accessCheck (St.blind s) b x cands n w mk =
      (accessCheck s b x cands n w mk).map (Option.map fun t => (BlockMeta.blind t.1, t.2)) := by
  unfold accessCheck
  rw [I.errnoAt_blind]
  split
  · rw [show (St.blind s).errnoView = St.blind s.errnoView from rfl, I.accessCheckIn_blind,
      show (St.blind s).acts = s.acts from rfl]
    cases accessCheckIn s.errnoView b x cands n w mk with
    | error e => rfl
    | ok r => cases r <;> rfl
  · exact I.accessCheckIn_blind s b x cands n w mk

private theorem I.accessVerdictIn_blind (s : St) (q : Ptr) (n : Nat) (w mk : Bool) :
    accessVerdictIn (St.blind s) q n w mk =
      (accessVerdictIn s q n w mk).map (Option.map fun t => (BlockMeta.blind t.1, t.2)) := by
  unfold accessVerdictIn
  simp only [I.rootSets_blind, I.accessCheck_blind]
  cases accessCheck s q.blk q.off.toNat (s.rootSets q) n w mk with
  | error e => rfl
  | ok r =>
    cases r with
    | none => rfl
    | some t => simp only [I.errnoAt_blind]; rfl

section
variable [Who] {A : List BlockId}

omit [Who] in
private theorem I.selfR_checkEffect (p : PPtr) (n : Nat) (w d : Bool) :
    SelfR (MemJ A) (checkEffect p n w d : M (List Nat)) := by
  unfold checkEffect
  refine SelfR.get_bind (fun s => ?_) (fun s => ?_)
  · show (if (St.blind s).accessFree = true then _ else _) = if s.accessFree = true then _ else _
    have ha : (St.blind s).accessFree = s.accessFree := rfl
    rw [ha]
    split
    · rfl
    · cases p with
      | val q =>
        simp only [St.accessVerdict_eq, checkForeign_mem, I.rootSets_blind]
        rw [I.accessVerdictIn_blind,
          show (St.blind s).relaxNone = St.blind s.relaxNone from rfl, I.accessVerdictIn_blind]
        cases accessVerdictIn s q n w true with
        | error e =>
          cases accessVerdictIn s.relaxNone q n false true with
          | error e' => rfl
          | ok r => cases r with
            | none => rfl
            | some t => rfl
        | ok r => cases r with
          | none => rfl
          | some t => rfl
      | _ => rfl
  · split
    · exact SelfR.pure' _
    · split
      · rename_i q
        simp only [checkForeign_mem]
        refine SelfR.bind (SelfR.pure' _) fun _ => ?_
        split
        · split
          · split
            · exact SelfR.ub' _
            · exact SelfR.pure' _
            · exact SelfR.bind (SelfR.modify' (fun _ => rfl) (fun _ => rfl)) fun _ => SelfR.pure' _
          · exact SelfR.ub' _
        · exact SelfR.pure' _
        · exact SelfR.bind (SelfR.modify' (fun _ => rfl) (fun _ => rfl)) fun _ => SelfR.pure' _
      · exact SelfR.pure' _

omit [Who] in
private theorem I.unmarkedInits_blind (s : St) (p : PPtr) (n : Nat) :
    (St.blind s).unmarkedInits p n = s.unmarkedInits p n := by
  unfold StG.unmarkedInits
  rw [show (St.blind s).accessFree = s.accessFree from rfl]
  split
  · rfl
  · cases p with
    | val q =>
      simp only [St.accessVerdict_eq, I.accessVerdictIn_blind]
      cases accessVerdictIn s q n false true with
      | error e => rfl
      | ok r => cases r with
        | none => rfl
        | some t => rfl
    | _ => rfl

omit [Who] in
private theorem I.noneRead_blind (s : St) (q : Ptr) (n : Nat) :
    (St.blind s).noneRead q n = s.noneRead q n := by
  unfold StG.noneRead
  simp only [St.accessVerdict_eq]
  rw [I.accessVerdictIn_blind,
    show (St.blind s).relaxNone = St.blind s.relaxNone from rfl, I.accessVerdictIn_blind]
  cases accessVerdictIn s q n false true with
  | error e =>
    cases accessVerdictIn s.relaxNone q n false true with
    | error e' => rfl
    | ok r => rfl
  | ok r => rfl

omit [Who] in
/-- `readInits` reads the records only through kind, size and the unmarked bytes. -/
private theorem I.readInits_blind (s : St) (p : PPtr) (n : Nat) :
    (St.blind s).readInits p n = s.readInits p n := by
  unfold StG.readInits
  cases p with
  | val q =>
    simp only [I.noneRead_blind, I.unmarkedInits_blind,
      show (St.blind s).relaxNone = St.blind s.relaxNone from rfl,
      show (St.blind s).accessFree = s.accessFree from rfl, HeapReg.recsOf_mem,
      show (St.blind s).mem = Mem.blind s.mem from rfl, I.meta?_blind]
    split
    · rfl
    · cases s.noneRead q n with
      | none => rfl
      | some why =>
        simp only
        cases s.relaxNone.unmarkedInits (.val q) n with
        | some z => rfl
        | none => cases s.mem.meta? q.blk <;> rfl
  | _ => exact I.unmarkedInits_blind s _ n

omit [Who] in
private theorem I.selfR_checkRead (p : PPtr) (n : Nat) :
    SelfR (MemJ A) (checkRead p n : M (List Nat × Option InitPz)) := by
  unfold checkRead
  refine SelfR.get_bind (fun s => by rw [I.readInits_blind]) fun s => ?_
  exact SelfR.bind (I.selfR_checkEffect p n false true) fun _ => SelfR.pure' _

omit [Who] in
private theorem I.selfR_checkWrite (p : PPtr) (n : Nat) :
    SelfR (MemJ A) (checkWrite p n : M (List Nat × Option InitPz)) := by
  unfold checkWrite
  exact SelfR.bind (I.selfR_checkEffect p n true false) fun _ => SelfR.pure' _

/-! ## The walk under `MemJ A ∧ AddrsA A` (`SelfAA`) -/

omit [Who] in
private theorem I.aa_pure {α : Type} {P : α → Prop} {a : α}
    (h : ∀ s : St, MemJ A s.mem → AddrsA A s.addrs → P a) : SelfAA A P (Pure.pure a : M α) := by
  intro o o' s s' l r t he hI hI' hs hx
  rw [run_pure] at hx; cases hx
  exact .inr (.inr ⟨_, _, run_pure _ _ _, ⟨rfl, h s hI.1 hI.2⟩, hs, hI, hI'⟩)

omit [Who] in
private theorem I.aa_throw {α : Type} {P : α → Prop} (e : Outcome) : SelfAA A P (throw e : M α) :=
  RSI.throw e

omit [Who] in
private theorem I.aa_bind {α β : Type} {P : α → Prop} {Q : β → Prop} {x : M α} {f : α → M β}
    (hx : SelfAA A P x) (hf : ∀ a, P a → SelfAA A Q (f a)) : SelfAA A Q (x >>= f) :=
  RSI.bind hx fun a _ h => h.1 ▸ hf a h.2

omit [Who] in
private theorem I.aa_mapM {α β : Type} {Pa : α → Prop} {Pb : β → Prop} {g : α → M β}
    (hg : ∀ a, Pa a → SelfAA A Pb (g a)) :
    ∀ xs : List α, (∀ a ∈ xs, Pa a) → SelfAA A (fun ys => ∀ b ∈ ys, Pb b) (xs.mapM g)
  | [], _ => I.aa_pure fun _ _ _ => by simp
  | a :: as, h => by
    rw [List.mapM_cons]
    refine I.aa_bind (hg a (h a List.mem_cons_self)) fun b hb => ?_
    refine I.aa_bind (I.aa_mapM hg as fun x hx => h x (List.mem_cons_of_mem _ hx)) fun bs hbs => ?_
    exact I.aa_pure fun _ _ _ y hy => by
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hb
      · exact hbs y hy

omit [Who] in
/-- `getAddrs` at two renamed states: the same table, which avoids `A`. -/
private theorem I.aa_getAddrs : SelfAA A (AddrsA A) (getAddrs : M Addrs) := by
  intro o o' s s' l r t he hI hI' hs hx
  have h1 : ∀ s : St, (getAddrs : M Addrs).run o s = .ret [] (.ok s.addrs, s) := fun _ => rfl
  rw [h1] at hx; cases hx
  exact .inr (.inr ⟨.ok s'.addrs, s', h1 _, ⟨hs.addrs, hI.2⟩, hs, hI, hI'⟩)

omit [Who] in
mutual
private theorem I.fill_avoid (l : Leaves) (hp : PAvoid A l.ptr) : ∀ t : Ty, VAvoid A (Val.fill l t)
  | .void => .unit
  | .int w => .int _ _
  | .byte w => .byte _
  | .fp f => .int _ _
  | .ptr _ => .ptr _ hp
  | .vec n t => .vec _ fun v hv => by
      rw [List.eq_of_mem_replicate hv]; exact I.fill_avoid l hp t
  | .arr n t => .agg _ fun v hv => by
      rw [List.eq_of_mem_replicate hv]; exact I.fill_avoid l hp t
  | .struct _ ts => .agg _ (I.fillList_avoid l hp ts)
private theorem I.fillList_avoid (l : Leaves) (hp : PAvoid A l.ptr) :
    ∀ (ts : List Ty), ∀ v ∈ Val.fillList l ts, VAvoid A v
  | [] => by simp [Val.fillList]
  | t :: ts => fun v hv => by
    simp only [Val.fillList, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact I.fill_avoid l hp t
    · exact I.fillList_avoid l hp ts v hv
end

omit [Who] in
private theorem I.addrOf_avoid {x : Option Ptr} (h : ∀ p, x = some p → p.blk ∉ A) :
    SelfAA A (VAvoid A) (addrOf "global" x : M Val) := by
  cases x with
  | none => exact I.aa_throw _
  | some p =>
    exact I.aa_pure fun _ _ _ => .ptr _ (PAvoid.val (h p rfl))

omit [Who] in
private theorem I.globals_get {A : List BlockId} {a : Addrs} (ha : AddrsA A a) (g : GlobalId) :
    ∀ p, a.globals[g]? = some p → p.blk ∉ A := fun p hp =>
  ha.globals p (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hp))

mutual
private theorem I.aa_constEval : ∀ c : Const, Equiv.Corr.constL4 c = true →
    SelfAA A (VAvoid A) (c.eval : M Val)
  | .int w k, _ => by rw [Const.eval_int]; exact I.aa_pure fun _ _ _ => .int _ _
  | .null as, _ => by
    rw [Const.eval_null]
    exact I.aa_pure fun _ _ ha => .ptr _ (PAvoid.val ha.null)
  | .poison t, _ => by
    rw [Const.eval_poison]
    exact I.aa_pure fun _ _ _ => I.fill_avoid _ (PAvoid.poison A) t
  | .undef t, _ => by
    rw [Const.eval_undef]
    exact I.aa_pure fun _ _ _ => I.fill_avoid _ (PAvoid.poison A) t
  | .zero t, _ => by
    rw [Const.eval_zero]
    exact I.aa_pure fun _ _ ha => I.fill_avoid _ (PAvoid.val ha.null) t
  | .global g as, _ => by
    rw [Const.eval]
    exact I.aa_bind I.aa_getAddrs fun a ha => I.addrOf_avoid (I.globals_get ha g)
  | .vec t cs, h => by
    simp only [Equiv.Corr.constL4, Bool.and_eq_true] at h
    rw [Const.eval]
    exact I.aa_bind (I.aa_constEvalList cs h.2) fun vs hvs => I.aa_pure fun _ _ _ => .vec _ hvs
  | .arr t cs, h => by
    simp only [Equiv.Corr.constL4, Bool.and_eq_true] at h
    rw [Const.eval]
    exact I.aa_bind (I.aa_constEvalList cs h.2) fun vs hvs => I.aa_pure fun _ _ _ => .agg _ hvs
  | .struct p cs, h => by
    cases p
    · simp only [Equiv.Corr.constL4] at h
      rw [Const.eval]
      exact I.aa_bind (I.aa_constEvalList cs h) fun vs hvs => I.aa_pure fun _ _ _ => .agg _ hvs
    · simp [Equiv.Corr.constL4] at h
  | .func _, h | .extern _, h | .blockaddr _ _, h => by simp [Equiv.Corr.constL4] at h
  | .bin .., h | .cast .., h | .gep .., h => by simp [Equiv.Corr.constL4] at h
private theorem I.aa_constEvalList : ∀ cs : List Const, Equiv.Corr.constL4L cs = true →
    SelfAA A (fun vs => ∀ v ∈ vs, VAvoid A v) (Const.evalList cs : M (List Val))
  | [], _ => by rw [Const.evalList]; exact I.aa_pure fun _ _ _ => by simp
  | c :: cs, h => by
    simp only [Equiv.Corr.constL4L, Bool.and_eq_true] at h
    rw [Const.evalList]
    exact I.aa_bind (I.aa_constEval c h.1) fun v hv =>
      I.aa_bind (I.aa_constEvalList cs h.2) fun vs hvs => I.aa_pure fun _ _ _ w hw => by
        rcases List.mem_cons.mp hw with rfl | hw
        · exact hv
        · exact hvs w hw
end

/-- An F4 operand whose register, if any, avoids `A`. -/
private theorem I.aa_opdEval {ρ : Env} :
    ∀ o : Opd, (∀ l v, o = .loc l → ρ[l]? = some v → VAvoid A v) →
      Equiv.Corr.opdL4 o = true → SelfAA A (VAvoid A) (o.eval ρ : M Val)
  | .loc lvl, hρ, _ => by
    cases hv : ρ[lvl]? with
    | some v =>
      rw [Opd.eval_loc hv]
      exact I.aa_pure fun _ _ _ => hρ lvl v rfl hv
    | none =>
      simp only [Opd.eval, hv]
      exact I.aa_throw _
  | .const c, _, h => by rw [Opd.eval_const]; exact I.aa_constEval c h


/-! ## From `SelfR` to `SelfAA` -/

omit [Who] in
/-- A blind program that keeps the address table, with a result predicate that holds of every
result. -/
private theorem I.aa_ofR {α : Type} {P : α → Prop} {x : M α} (h : SelfR (MemJ A) x)
    (hx : Fixes StG.addrs x) (hP : ∀ a, P a) : SelfAA A P x :=
  RSI.mono (RSI.addrsK (AddrsA A) h hx hx) fun a _ hab => ⟨hab, hP a⟩

omit [Who] in
private theorem I.aa_bindR {α β : Type} {Q : β → Prop} {x : M α} {f : α → M β}
    (hx : SelfR (MemJ A) x) (hxk : Fixes StG.addrs x) (hf : ∀ a, SelfAA A Q (f a)) :
    SelfAA A Q (x >>= f) :=
  RSI.bind (I.aa_ofR (P := fun _ => True) hx hxk fun _ => trivial) fun a _ h => h.1 ▸ hf a

omit [Who] in
/-- A pure computation lifted from `Except`: its result satisfies `P` when every `.ok` does. -/
private theorem I.aa_liftExcept {α : Type} {P : α → Prop} (x : Except Outcome α)
    (hP : ∀ a, x = .ok a → P a) : SelfAA A P (IR.liftExcept x : M α) := by
  cases x with
  | error e => exact I.aa_throw e
  | ok a => exact I.aa_pure fun _ _ _ => hP a rfl

end

/-! ## Values computed by the non-memory instructions avoid `A` -/

section
variable {A : List BlockId}

theorem I.exc_bind {α β : Type} {x : Except Outcome α} {f : α → Except Outcome β} {v : β}
    (h : (x >>= f) = .ok v) : ∃ a, x = .ok a ∧ f a = .ok v := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem I.ofLanes_avoid (A : List BlockId) (w : Nat) (xs : List (PVal w)) : VAvoid A (Val.ofLanes w xs) :=
  .vec _ fun v hv => by
    simp only [List.mem_map] at hv
    obtain ⟨x, _, rfl⟩ := hv; exact .int _ _

theorem I.binOp_avoid (A : List BlockId) {op : IBinOp} {fl : IFlags} {w : Nat} {a b v : Val}
    (h : Val.binOp (m := Except Outcome) op fl w a b = .ok v) : VAvoid A v := by
  unfold Val.binOp at h
  split at h
  · obtain ⟨_, _, h⟩ := I.exc_bind h
    obtain ⟨_, _, h⟩ := I.exc_bind h
    split at h
    · obtain ⟨_, _, h⟩ := I.exc_bind h
      cases h; exact I.ofLanes_avoid A _ _
    · cases h
  · obtain ⟨_, _, h⟩ := I.exc_bind h
    obtain ⟨_, _, h⟩ := I.exc_bind h
    obtain ⟨_, _, h⟩ := I.exc_bind h
    cases h; exact .int _ _

theorem I.icmp_avoid (A : List BlockId) {p : ICmpPred} {s : Bool} {w : Nat} {a b v : Val}
    (h : Val.icmp (m := Except Outcome) p s w a b = .ok v) : VAvoid A v := by
  unfold Val.icmp at h
  split at h
  · obtain ⟨_, _, h⟩ := I.exc_bind h
    obtain ⟨_, _, h⟩ := I.exc_bind h
    split at h
    · cases h; exact I.ofLanes_avoid A _ _
    · cases h
  · obtain ⟨_, _, h⟩ := I.exc_bind h
    obtain ⟨_, _, h⟩ := I.exc_bind h
    cases h; exact .int _ _

theorem I.cast_avoid (A : List BlockId) {op : CastOp} {fl : CastFlags} {w w' : Nat} {a v : Val}
    (h : Val.cast (m := Except Outcome) op fl w w' a = .ok v) : VAvoid A v := by
  unfold Val.cast at h
  split at h
  · obtain ⟨_, _, h⟩ := I.exc_bind h
    cases h; exact I.ofLanes_avoid A _ _
  · obtain ⟨_, _, h⟩ := I.exc_bind h
    cases h; exact .int _ _

theorem I.exc_map {α β : Type} {x : Except Outcome α} {f : α → β} {v : β}
    (h : (f <$> x) = .ok v) : ∃ a, x = .ok a ∧ f a = v := by
  cases x with
  | error e => cases h
  | ok a => cases h; exact ⟨a, rfl, rfl⟩

theorem I.exc_mapM {α β : Type} {P : β → Prop} {g : α → Except Outcome β} :
    ∀ (xs : List α) (ys : List β), (∀ a ∈ xs, ∀ b, g a = .ok b → P b) → xs.mapM g = .ok ys →
      ∀ y ∈ ys, P y
  | [], ys, _, h => by cases h; simp
  | a :: as, ys, hg, h => by
    rw [List.mapM_cons] at h
    obtain ⟨b, hb, h⟩ := I.exc_bind h
    obtain ⟨bs, hbs, h⟩ := I.exc_bind h
    cases h
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hg a List.mem_cons_self _ hb
    · exact I.exc_mapM as bs (fun x hx => hg x (List.mem_cons_of_mem _ hx)) hbs y hy

theorem I.poisonOf_avoid (t : Ty) : VAvoid A (Val.poisonOf t) :=
  I.fill_avoid _ (PAvoid.poison A) t

theorem I.asVec_avoid {v : Val} {vs : List Val} (hv : VAvoid A v)
    (h : Val.asVec (m := Except Outcome) v = .ok vs) : ∀ x ∈ vs, VAvoid A x := by
  cases hv <;> cases h
  assumption

theorem I.asAgg_avoid {v : Val} {vs : List Val} (hv : VAvoid A v)
    (h : Val.asAgg (m := Except Outcome) v = .ok vs) : ∀ x ∈ vs, VAvoid A x := by
  cases hv <;> cases h
  assumption

theorem I.select1_avoid {t : Ty} {c a b v : Val} (ha : VAvoid A a) (hb : VAvoid A b)
    (h : Val.select1 (m := Except Outcome) t c a b = .ok v) : VAvoid A v := by
  unfold Val.select1 at h
  obtain ⟨x, _, h⟩ := I.exc_bind h
  cases h
  unfold PVal.selectWith; split
  · exact I.poisonOf_avoid t
  · split
    · exact ha
    · exact hb

theorem I.select_avoid {t : Ty} {c a b v : Val} (ha : VAvoid A a) (hb : VAvoid A b)
    (h : Val.select (m := Except Outcome) t c a b = .ok v) : VAvoid A v := by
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
      exact I.select1_avoid (I.asVec_avoid ha has a' hm''.1) (I.asVec_avoid hb hbs b' hm''.2) hy
    · cases h
  · exact I.select1_avoid ha hb h

theorem I.extractValue_avoid : ∀ (is : List Nat) {a v : Val}, VAvoid A a →
    Val.extractValue (m := Except Outcome) a is = .ok v → VAvoid A v
  | [], a, v, ha, h => by cases h; exact ha
  | i :: is, a, v, ha, h => by
    unfold Val.extractValue at h
    obtain ⟨vs, hvs, h⟩ := I.exc_bind h
    split at h
    · rename_i e he
      exact I.extractValue_avoid is (I.asAgg_avoid ha hvs e (List.mem_of_getElem? he)) h
    · cases h

theorem I.set_avoid {vs : List Val} {i : Nat} {e : Val} (hvs : ∀ x ∈ vs, VAvoid A x)
    (he : VAvoid A e) : ∀ x ∈ vs.set i e, VAvoid A x := fun x hx => by
  rcases List.mem_or_eq_of_mem_set hx with hx | rfl
  · exact hvs x hx
  · exact he

theorem I.insertValue_avoid : ∀ (is : List Nat) {a e v : Val}, VAvoid A a → VAvoid A e →
    Val.insertValue (m := Except Outcome) a e is = .ok v → VAvoid A v
  | [], a, e, v, _, he, h => by cases h; exact he
  | i :: is, a, e, v, ha, he, h => by
    unfold Val.insertValue at h
    obtain ⟨vs, hvs, h⟩ := I.exc_bind h
    split at h
    · rename_i c hc
      obtain ⟨w, hw, h⟩ := I.exc_bind h
      cases h
      exact .agg _ (I.set_avoid (I.asAgg_avoid ha hvs)
        (I.insertValue_avoid is (I.asAgg_avoid ha hvs c (List.mem_of_getElem? hc)) he hw))
    · cases h

theorem I.extractElement_avoid {vt : Ty} {w : Nat} {a j v : Val} (ha : VAvoid A a)
    (h : Val.extractElement (m := Except Outcome) vt w a j = .ok v) : VAvoid A v := by
  unfold Val.extractElement at h
  obtain ⟨vs, hvs, h⟩ := I.exc_bind h
  obtain ⟨x, _, h⟩ := I.exc_bind h
  cases h
  cases x with
  | val i =>
    simp only [Val.extractLane]
    cases hg : vs[i.toNat]? with
    | none => exact I.poisonOf_avoid _
    | some y => exact I.asVec_avoid ha hvs y (List.mem_of_getElem? hg)
  | poison => exact I.poisonOf_avoid _

theorem I.insertElement_avoid {vt : Ty} {w : Nat} {a e j v : Val} (ha : VAvoid A a)
    (he : VAvoid A e)
    (h : Val.insertElement (m := Except Outcome) vt w a e j = .ok v) : VAvoid A v := by
  unfold Val.insertElement at h
  obtain ⟨vs, hvs, h⟩ := I.exc_bind h
  obtain ⟨x, _, h⟩ := I.exc_bind h
  cases h
  unfold Val.insertLane; split
  · split
    · exact .vec _ (I.set_avoid (I.asVec_avoid ha hvs) he)
    · exact I.poisonOf_avoid _
  · exact I.poisonOf_avoid _

theorem I.shuffle_avoid {t : Ty} {a b v : Val} {mask : List (Option Nat)} (ha : VAvoid A a)
    (hb : VAvoid A b)
    (h : Val.shuffle (m := Except Outcome) t a b mask = .ok v) : VAvoid A v := by
  unfold Val.shuffle at h
  obtain ⟨as, has, h⟩ := I.exc_bind h
  obtain ⟨bs, hbs, h⟩ := I.exc_bind h
  obtain ⟨ls, hls, h⟩ := I.exc_bind h
  cases h
  refine .vec _ (I.exc_mapM _ _ ?_ hls)
  intro o _ y hy
  split at hy
  · cases hy; exact I.poisonOf_avoid _
  · split at hy
    · next l hl =>
      cases hy
      rcases List.mem_append.mp (List.mem_of_getElem? hl) with hl | hl
      · exact I.asVec_avoid ha has _ hl
      · exact I.asVec_avoid hb hbs _ hl
    · cases hy

end


theorem I.cast_notPtr {op : CastOp} {fl : CastFlags} {w w' : Nat} {a v : Val}
    (h : Val.cast (m := Except Outcome) op fl w w' a = .ok v) : ∀ p, v ≠ .ptr p := by
  unfold Val.cast at h
  split at h
  · obtain ⟨_, _, h⟩ := I.exc_bind h
    cases h; intro p hp; cases hp
  · obtain ⟨_, _, h⟩ := I.exc_bind h
    cases h; intro p hp; cases hp

/-! ## Load: pointers, the read and its value -/

section
variable [Who] {A : List BlockId}

omit [Who] in
private theorem I.unpackLanes_int (w : Nat) : ∀ (n d k : Nat), ∀ v ∈ unpackLanes w n d k, ∃ x, v = .int w x
  | 0, _, _ => by simp [unpackLanes]
  | n + 1, d, k => by
    intro v hv
    simp only [unpackLanes, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact ⟨_, rfl⟩
    · exact I.unpackLanes_int w n _ _ v hv

omit [Who] in
private theorem I.loadU_ok_decode {m : Mem} {t : Ty} {p : PPtr} {a : Nat} {v : Val}
    (h : m.loadU t p a = .ok v) : ∃ bs, v = IR.decode t bs := by
  simp only [Mem.loadU, bind, Except.bind, pure, Except.pure] at h
  repeat' (split at h <;> try (first | cases h | skip))
  all_goals first
    | exact ⟨_, (Except.ok.inj h).symm⟩
    | exact ⟨_, rfl⟩
    | (simp only [throw, throwThe, MonadExceptOf.throw] at *; done)
    | skip

omit [Who] in
private theorem I.loadViaU_ok_decode {m : Mem} {sp : AccSpace} {t : Ty} {p : PPtr} {a : Nat} {v : Val}
    (h : m.loadViaU sp t p a = .ok v) : ∃ bs, v = IR.decode t bs := by
  unfold Mem.loadViaU at h
  split at h
  · exact I.loadU_ok_decode h
  · simp only [bind, Except.bind] at h
    split at h; · cases h
    exact I.loadU_ok_decode h

omit [Who] in
private theorem I.aa_get_bind {α : Type} {P : α → Prop} {k : St → M α}
    (hk : ∀ s, k (St.blind s) = k s) (hk' : ∀ s, SelfAA A P (k s)) : SelfAA A P (get >>= k) := by
  have e : ∀ o s, (get >>= k : M α).run o s = (k s).run o s := fun o s => by
    rw [run_bind_ok (IR.run_get o s), T.prepend_nil]
  intro o o' s s' l r t he hI hI' hs hx
  rw [e] at hx
  have hks : k s' = k s := by rw [← hk s', ← hk s]; exact congrArg k hs.symm
  rw [e, hks]
  exact hk' s o o' s s' l r t he hI hI' hs hx

omit [Who] in
private theorem I.aa_asPtr {v : Val} (hv : VAvoid A v) : SelfAA A (PAvoid A) (v.asPtr : M PPtr) := by
  cases hv with
  | ptr p hp => exact I.aa_pure fun _ _ _ => hp
  | _ => exact I.aa_throw _

omit [Who] in
private theorem I.aa_resolveR {p : PPtr} (hp : PAvoid A p) (n al : Nat) :
    SelfAA A (fun r : PPtr × Nat => PAvoid A r.1) (p.resolveR n al : M (PPtr × Nat)) := by
  unfold PPtr.resolveR
  split
  · exact absurd rfl (hp.2 _ _ _ _)
  · exact I.aa_pure fun _ _ _ => hp
  · exact I.aa_pure fun _ _ _ => hp

omit [Who] in
private theorem I.aa_memRead {α : Type} {P : α → Prop} {f : Mem → Except Outcome α}
    (h : ReadBlind (MemJ A) f) (hP : ∀ mm a, f mm = .ok a → P a) : SelfAA A P (memRead f : M α) :=
  RSI.addrsK (AddrsA A) (x := memRead f) (y := memRead f) (R := fun a b => a = b ∧ P a)
    (fun o o' s s' l r t _ hI hI' hs hx => by
      rw [run_memRead] at hx; cases hx
      refine .inr (.inr ⟨_, _, run_memRead _ _ _, ?_, hs, hI, hI'⟩)
      have hR := h _ _ hs.mem hI hI'
      cases h1 : f s.mem <;> cases h2 : f s'.mem <;> rw [h1, h2] at hR
      · exact hR
      · exact hR.elim
      · exact hR.elim
      · exact ⟨hR, hP _ _ h1⟩)
    (akeeps_memRead _) (akeeps_memRead _)

omit [Who] in
private theorem I.selfR_poisonInits (z : Option InitPz) : SelfR (MemJ A) (poisonInits z : M Unit) := by
  unfold poisonInits
  split
  · exact SelfR.pure' _
  · split
    · exact SelfR.pure' _
    · exact SelfR.ub' _

omit [Who] in
private theorem I.noPtrTop_decode : ∀ (t : Ty), Equiv.Corr.memTyL t = true →
    ∀ bs, Equiv.Sim.InstrF3.NoPtrTop (IR.decode t bs)
  | .int w, _, bs => by simp only [IR.decode]; trivial
  | .vec n (.int w), _, bs => by
    simp only [IR.decode]
    split
    · intro v hv q hq
      simp only [List.mem_map] at hv
      obtain ⟨c, -, rfl⟩ := hv
      cases hq
    · split
      · intro v hv q hq
        obtain ⟨x, rfl⟩ := I.unpackLanes_int w _ _ _ v hv
        cases hq
      · intro v hv q hq
        simp only [List.mem_replicate] at hv
        rw [hv.2] at hq; cases hq
  | .arr n e, _, bs => by simp only [IR.decode]; trivial
  | .struct false ts, _, bs => by simp only [IR.decode]; trivial
  | .vec _ (.vec _ _), h, _ | .vec _ (.ptr _), h, _ | .vec _ (.fp _), h, _ | .vec _ (.byte _), h, _
  | .vec _ .void, h, _ | .vec _ (.arr _ _), h, _ | .vec _ (.struct _ _), h, _ => by
    simp [Equiv.Corr.memTyL] at h
  | .void, h, _ | .ptr _, h, _ | .fp _, h, _ | .byte _, h, _ | .struct true _, h, _ => by
    simp [Equiv.Corr.memTyL] at h

end

/-! ## The instruction step -/

section
variable [Who] {A : List BlockId}

private theorem I.aa_blockSize (b : BlockId) : SelfAA A (fun _ => True) (blockSize? b : M (Option Nat)) := by
  have e : (blockSize? b : M (Option Nat)) = memRead (fun m => .ok ((m.meta? b).map (·.size))) := by
    rw [blockSize?_mem]; apply SemM.ext; intro o s; rw [run_memRead_at]; rfl
  rw [e]
  refine I.aa_memRead (fun m m' hm _ _ => ?_) fun _ _ _ => trivial
  have h := congrArg (fun m : Mem => (m.meta? b).map (·.size)) hm
  simp only [I.meta?_blind, Option.map_map] at h
  exact h

omit [Who] in
private theorem I.selfR_gepWalk : ∀ (t : Ty) (is : List Int), SelfR (MemJ A) (gepWalk t is : M (List Int))
  | _, [] => by simp only [gepWalk]; exact SelfR.pure' _
  | t, i :: is => by
    cases t <;> simp only [gepWalk]
    all_goals first
      | exact SelfR.throwIllFormed' _
      | exact SelfR.bind (I.selfR_gepWalk _ is) fun _ => SelfR.pure' _
      | skip
    split
    · split
      · exact SelfR.bind (I.selfR_gepWalk _ is) fun _ => SelfR.pure' _
      · exact SelfR.throwIllFormed' _
    · exact SelfR.throwIllFormed' _

omit [Who] in
private theorem I.selfR_gepTerms (t : Ty) (is : List Int) : SelfR (MemJ A) (gepTerms t is : M (List Int)) := by
  cases is with
  | nil => exact SelfR.pure' _
  | cons i is => exact SelfR.bind (I.selfR_gepWalk _ is) fun _ => SelfR.pure' _

private theorem I.aa_gep (fl : GepFlags) (t : Ty) {p : PPtr} (hp : PAvoid A p)
    (idxs : List ((w : Nat) × PVal w)) (as : AddrSpace) (hg : (fl.inbounds || !(fl.nusw || fl.nuw)) = true) :
    SelfAA A (PAvoid A) (gep fl t p idxs as : M PPtr) := by
  unfold gep
  split
  case h_2 => exact I.aa_pure fun _ _ _ => PAvoid.poison A
  dsimp only
  split
  · exact I.aa_pure fun _ _ _ => PAvoid.poison A
  split
  · exact I.aa_pure fun _ _ _ => PAvoid.poison A
  refine I.aa_bindR (I.selfR_gepTerms _ _) (akeeps_gepTerms _ _) fun ts => ?_
  refine I.aa_bindR (I.selfR_gepTerms _ _) (akeeps_gepTerms _ _) fun us => ?_
  split
  · exact I.aa_pure fun _ _ _ => PAvoid.poison A
  rename_i hnov
  rcases p with q | ⟨a, r, sole, st⟩ | _
  rotate_right
  · exact I.aa_pure fun _ _ _ => PAvoid.poison A
  rotate_right
  · exact absurd rfl (hp.2 _ _ _ _)
  all_goals dsimp only
  all_goals
    repeat' first
      | exact I.aa_pure fun _ _ _ => PAvoid.poison A
      | exact I.aa_pure fun _ _ _ => PAvoid.val (q := { blk := q.blk, off := _, tags := q.tags }) (hp.1 q rfl)
      | exact I.aa_throw _
      | refine I.aa_bind (I.aa_throw _) fun _ _ => ?_
      | split
  case h_1.isFalse.isFalse.isFalse.val.isFalse.isFalse.isTrue =>
    refine I.aa_bind (P := fun _ => True) (I.aa_blockSize q.blk) fun (sz : Option Nat) (_ : True) => ?_
    rcases sz with _ | sz
    · exact I.aa_pure fun _ _ _ => PAvoid.poison A
    dsimp only
    split
    · exact I.aa_pure fun _ _ _ => PAvoid.val (q := { blk := q.blk, off := _, tags := q.tags }) (hp.1 q rfl)
    · exact I.aa_pure fun _ _ _ => PAvoid.poison A
  all_goals
    exfalso
    have hfl : ¬(!(fl.inbounds || fl.nusw || fl.nuw) ||
        (List.map (fun x => x.fst) ‹List (Int × Bool × Bool)›).all fun x => x == 0) = true := by
      assumption
    have hin : ¬fl.inbounds = true := by assumption
    revert hg hfl hin
    generalize (List.map (fun x => x.fst) ‹List (Int × Bool × Bool)›).all _ = z
    rcases fl with ⟨_ | _, _ | _, _ | _⟩ <;> revert z <;> decide

/-- **Share I of M3**: one non-call instruction step keeps the self-relation
`SelfAA A` with a result that avoids `A`, given the load and store leaves (share H's
`LoadLeafStmt`/`StoreLeafStmt`). -/
theorem inst_ok (hL : LoadLeafStmt) (hS : StoreLeafStmt) : InstStmt := by
  intro cfg m A hm hd fn l ρ i hfn hi hc hg hρ hu
  have hrg : ∀ {o : Opd}, o ∈ i.opdTys.map Prod.fst →
      ∀ l v, o = .loc l → ρ[l]? = some v → VAvoid A v := fun hmem => by
    obtain ⟨⟨o, t⟩, hot, rfl⟩ := List.mem_map.mp hmem
    exact EnvAvoidL.opd hρ hu hot
  cases i with
  | bin op fl w a b x =>
    simp only [Equiv.Corr.instL4, Bool.and_eq_true] at hi
    simp only [checkInstEffect, checkCasWrite, poisonInits, nosyncLate, Inst.syncAtomic?, Inst.exec, pure_bind, bind_pure, bind_assoc]
    exact I.aa_bind (I.aa_opdEval a (hrg (by simp [Inst.opdTys])) hi.1) fun va _ => I.aa_bind (I.aa_opdEval b (hrg (by simp [Inst.opdTys])) hi.2) fun vb _ =>
      (binOp_MG_all (H := Mem) op fl w va vb) ▸ I.aa_liftExcept _ fun v hv => I.binOp_avoid A hv
  | icmp p sg t a b =>
    simp only [Equiv.Corr.instL4, Bool.and_eq_true] at hi
    obtain ⟨⟨ht, ha⟩, hb⟩ := hi
    simp only [checkInstEffect, checkCasWrite, poisonInits, nosyncLate, Inst.syncAtomic?, Inst.exec, pure_bind, bind_pure, bind_assoc]
    obtain ⟨w, hw⟩ : ∃ w, ∀ x y : Val, icmpVal (H := Mem) p sg t x y = Val.icmp p sg w x y := by
      cases t with
      | int w => exact ⟨w, fun _ _ => rfl⟩
      | vec n e =>
        cases e with
        | int w => exact ⟨w, fun _ _ => rfl⟩
        | _ => simp [Equiv.Corr.intOrVecL, Equiv.Corr.intTyL, Equiv.Corr.vecIntL] at ht
      | _ => simp [Equiv.Corr.intOrVecL, Equiv.Corr.intTyL, Equiv.Corr.vecIntL] at ht
    exact I.aa_bind (I.aa_opdEval a (hrg (by simp [Inst.opdTys])) ha) fun va _ => I.aa_bind (I.aa_opdEval b (hrg (by simp [Inst.opdTys])) hb) fun vb _ =>
      (hw va vb).symm ▸ (icmp_MG_all (H := Mem) p sg w va vb) ▸
        I.aa_liftExcept _ fun v hv => I.icmp_avoid A hv
  | select ct t c a b =>
    simp only [Equiv.Corr.instL4, Bool.and_eq_true] at hi
    obtain ⟨⟨⟨⟨_, _⟩, hc'⟩, ha⟩, hb⟩ := hi
    simp only [checkInstEffect, checkCasWrite, poisonInits, nosyncLate, Inst.syncAtomic?, Inst.exec, pure_bind, bind_pure, bind_assoc]
    exact I.aa_bind (I.aa_opdEval c (hrg (by simp [Inst.opdTys])) hc') fun vc _ => I.aa_bind (I.aa_opdEval a (hrg (by simp [Inst.opdTys])) ha) fun va hva =>
      I.aa_bind (I.aa_opdEval b (hrg (by simp [Inst.opdTys])) hb) fun vb hvb =>
      (select_MG_all (H := Mem) t vc va vb) ▸ I.aa_liftExcept _ fun v hv => I.select_avoid hva hvb hv
  | extractValue t a is =>
    simp only [Equiv.Corr.instL4, Bool.and_eq_true] at hi
    simp only [checkInstEffect, checkCasWrite, poisonInits, nosyncLate, Inst.syncAtomic?, Inst.exec, pure_bind, bind_pure, bind_assoc]
    exact I.aa_bind (I.aa_opdEval a (hrg (by simp [Inst.opdTys])) hi.2) fun va hva =>
      (extractValue_MG (H := Mem) va is) ▸ I.aa_liftExcept _ fun v hv => I.extractValue_avoid is hva hv
  | insertValue t a et e is =>
    simp only [Equiv.Corr.instL4, Bool.and_eq_true] at hi
    obtain ⟨⟨⟨_, ha⟩, _⟩, he⟩ := hi
    simp only [checkInstEffect, checkCasWrite, poisonInits, nosyncLate, Inst.syncAtomic?, Inst.exec, pure_bind, bind_pure, bind_assoc]
    exact I.aa_bind (I.aa_opdEval a (hrg (by simp [Inst.opdTys])) ha) fun va hva => I.aa_bind (I.aa_opdEval e (hrg (by simp [Inst.opdTys])) he) fun ve hve =>
      (insertValue_MG (H := Mem) va ve is) ▸ I.aa_liftExcept _ fun v hv => I.insertValue_avoid is hva hve hv
  | extractElement t a iw j =>
    simp only [Equiv.Corr.instL4, Bool.and_eq_true] at hi
    obtain ⟨⟨_, ha⟩, hj⟩ := hi
    simp only [checkInstEffect, checkCasWrite, poisonInits, nosyncLate, Inst.syncAtomic?, Inst.exec, pure_bind, bind_pure, bind_assoc]
    exact I.aa_bind (I.aa_opdEval a (hrg (by simp [Inst.opdTys])) ha) fun va hva => I.aa_bind (I.aa_opdEval j (hrg (by simp [Inst.opdTys])) hj) fun vj _ =>
      (extractElement_MG (H := Mem) t iw va vj) ▸ I.aa_liftExcept _ fun v hv => I.extractElement_avoid hva hv
  | insertElement t a e iw j =>
    simp only [Equiv.Corr.instL4, Bool.and_eq_true] at hi
    obtain ⟨⟨⟨_, ha⟩, he⟩, hj⟩ := hi
    simp only [checkInstEffect, checkCasWrite, poisonInits, nosyncLate, Inst.syncAtomic?, Inst.exec, pure_bind, bind_pure, bind_assoc]
    exact I.aa_bind (I.aa_opdEval a (hrg (by simp [Inst.opdTys])) ha) fun va hva => I.aa_bind (I.aa_opdEval e (hrg (by simp [Inst.opdTys])) he) fun ve hve =>
      I.aa_bind (I.aa_opdEval j (hrg (by simp [Inst.opdTys])) hj) fun vj _ =>
      (insertElement_MG (H := Mem) t iw va ve vj) ▸ I.aa_liftExcept _ fun v hv => I.insertElement_avoid hva hve hv
  | shuffleVector t a b mask =>
    simp only [Equiv.Corr.instL4, Bool.and_eq_true] at hi
    obtain ⟨⟨_, ha⟩, hb⟩ := hi
    simp only [checkInstEffect, checkCasWrite, poisonInits, nosyncLate, Inst.syncAtomic?, Inst.exec, pure_bind, bind_pure, bind_assoc]
    exact I.aa_bind (I.aa_opdEval a (hrg (by simp [Inst.opdTys])) ha) fun va hva => I.aa_bind (I.aa_opdEval b (hrg (by simp [Inst.opdTys])) hb) fun vb hvb =>
      (shuffle_MG (H := Mem) t.vecElt va vb mask) ▸ I.aa_liftExcept _ fun v hv => I.shuffle_avoid hva hvb hv
  | cast op fl src dst a =>
    simp only [Equiv.Corr.instL4, Bool.and_eq_true, decide_eq_true_eq] at hi
    obtain ⟨⟨⟨hop, hs⟩, hd'⟩, ha⟩ := hi
    simp only [checkInstEffect, checkCasWrite, poisonInits, nosyncLate, Inst.syncAtomic?, Inst.exec, pure_bind, bind_pure, bind_assoc]
    have hpr : ∀ v : Val, (∀ p, v ≠ .ptr p) →
        provRes (H := Mem) ρ (Inst.i2pSlice fn l (.cast op fl src dst a)) v = pure v := by
      intro v hv
      unfold provRes
      split
      · rfl
      · exact absurd rfl (hv _)
      · rfl
    have hcv : ∀ x : Val, SelfAA A (fun v => VAvoid A v ∧ ∀ p, v ≠ .ptr p)
        (castVal (H := Mem) op fl src dst x : M Val) := by
      intro x
      have hc1 : ∀ w w', SelfAA A (fun v => VAvoid A v ∧ ∀ p, v ≠ .ptr p)
          (Val.cast (m := M) op fl w w' x) := fun w w' =>
        (cast_MG_all (H := Mem) op fl w w' x) ▸ I.aa_liftExcept _ fun v hv =>
          ⟨I.cast_avoid A hv, I.cast_notPtr hv⟩
      rcases hop with rfl | rfl | rfl <;> (simp only [castVal]; split) <;>
        first | exact hc1 _ _ | exact I.aa_throw _
    exact I.aa_bind (I.aa_opdEval a (hrg (by simp [Inst.opdTys])) ha) fun va _ => I.aa_bind (hcv va) fun v hv =>
      (hpr v hv.2).symm ▸ I.aa_pure fun _ _ _ => hv.1
  | call c => exact absurd rfl (hc c)
  | alloca t cw cnt al sd =>
    simp only [checkInstEffect, checkCasWrite, poisonInits, nosyncLate, Inst.syncAtomic?, Inst.exec, pure_bind, bind_pure]
    exact I.aa_throw _
  | load t p al vol md atm sp =>
    simp only [Equiv.Corr.instL4, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_eq_eq_not, Bool.not_true, Option.isNone_iff_eq_none] at hi
    obtain ⟨⟨⟨⟨⟨hmt, hp⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hi
    simp only [checkInstEffect, checkCasWrite, nosyncLate, Inst.syncAtomic?, Inst.exec, pure_bind,
      bind_assoc, Bool.false_eq_true, ↓reduceIte, access_mem, memAccess]
    refine I.aa_get_bind (fun s => rfl) fun s => ?_
    refine I.aa_bind (P := fun _ => True) ?_ fun x _ => ?_
    · split
      · exact I.aa_pure fun _ _ _ => trivial
      · exact I.aa_bind (I.aa_opdEval p (hrg (by simp [Inst.opdTys])) hp) fun v hv => I.aa_bind (I.aa_asPtr hv) fun q hq =>
          I.aa_bind (I.aa_resolveR hq _ _) fun r _ =>
            I.aa_ofR (I.selfR_checkRead _ _) (akeeps_checkRead _ _) fun _ => trivial
    · refine I.aa_bind (I.aa_opdEval p (hrg (by simp [Inst.opdTys])) hp) fun v hv => I.aa_bind (I.aa_asPtr hv) fun q hq =>
        I.aa_bind (I.aa_resolveR hq _ _) fun r hr => ?_
      -- v0.3.1: the load runs `loadViaUB bar`; under `MemJ A` it is `loadViaU`
      -- (`loadViaUB_eq_of_memJ`), whatever `bar`, so the leaf covers it.
      have hgen : ∀ bar, ReadBlind (MemJ A)
          (fun mm : Mem => (mm.maskUnread r.1 x.1).loadViaUB bar {} t r.1 r.2) ∧
          ∀ (mm : Mem) v, (mm.maskUnread r.1 x.1).loadViaUB bar {} t r.1 r.2 = .ok v →
            VAvoid A v ∧ Equiv.Sim.InstrF3.NoPtrTop v := fun bar => by
        refine ⟨fun m m' hren hJ hJ' => ?_, fun mm v hv => ?_⟩
        · simp only
          rw [loadViaUB_eq_of_memJ (hJ.maskUnread _ _) hr, loadViaUB_eq_of_memJ (hJ'.maskUnread _ _) hr]
          exact (hL A {} t r.1 r.2 x.1 hmt hr).1 m m' hren hJ hJ'
        · have hv' := loadViaU_of_loadViaUB_ok hv
          refine ⟨(hL A {} t r.1 r.2 x.1 hmt hr).2 mm v hv', ?_⟩
          obtain ⟨bs, rfl⟩ := I.loadViaU_ok_decode hv'
          exact I.noPtrTop_decode t hmt bs
      refine I.aa_bind (P := fun v => VAvoid A v ∧ Equiv.Sim.InstrF3.NoPtrTop v) ?_ fun v hv => ?_
      · split
        · refine I.aa_get_bind (fun s => rfl) fun s => ?_
          refine I.aa_bind (I.aa_memRead (hgen _).1 (hgen _).2) fun v hv => ?_
          rw [Equiv.Sim.InstrF3.apply_empty v hv.2]
          exact I.aa_pure fun _ _ _ => hv
        · refine I.aa_bind (I.aa_memRead (hgen _).1 (hgen _).2) fun v hv => ?_
          rw [Equiv.Sim.InstrF3.apply_empty v hv.2]
          exact I.aa_pure fun _ _ _ => hv
      · exact I.aa_bindR (I.selfR_poisonInits _) (akeeps_poisonInits _) fun _ =>
          I.aa_pure fun _ _ _ => hv.1
  | store t v p al vol atm sp =>
    simp only [Equiv.Corr.instL4, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_eq_eq_not, Bool.not_true, Option.isNone_iff_eq_none] at hi
    obtain ⟨⟨⟨⟨⟨hmt, hv⟩, hp⟩, rfl⟩, rfl⟩, rfl⟩ := hi
    simp only [checkInstEffect, checkCasWrite, nosyncLate, Inst.syncAtomic?, Inst.exec, pure_bind,
      bind_assoc, Bool.false_eq_true, ↓reduceIte, access_mem, memAccess]
    refine I.aa_get_bind (fun s => rfl) fun s => ?_
    refine I.aa_bind (P := fun _ => True) ?_ fun x _ => ?_
    · split
      · exact I.aa_pure fun _ _ _ => trivial
      · exact I.aa_bind (I.aa_opdEval p (hrg (by simp [Inst.opdTys])) hp) fun v hv => I.aa_bind (I.aa_asPtr hv) fun q hq =>
          I.aa_bind (I.aa_resolveR hq _ _) fun r _ =>
            I.aa_ofR (I.selfR_checkWrite _ _) (akeeps_checkWrite _ _) fun _ => trivial
    · refine I.aa_bind (I.aa_opdEval v (hrg (by simp [Inst.opdTys])) hv) fun w _ => ?_
      refine I.aa_bind (I.aa_opdEval p (hrg (by simp [Inst.opdTys])) hp) fun u hu => I.aa_bind (I.aa_asPtr hu) fun q hq =>
        I.aa_bind (I.aa_resolveR hq _ _) fun r hr => ?_
      refine I.aa_bindR (SelfR.memWrite' (hS A {} t r.1 w r.2 hmt hr)) (akeeps_memWrite _) fun _ => ?_
      exact I.aa_bindR (I.selfR_poisonInits _) (akeeps_poisonInits _) fun _ =>
        I.aa_pure fun _ _ _ => .unit
  | gep fl t b is as =>
    simp only [Equiv.Corr.instL4, Bool.and_eq_true] at hi
    obtain ⟨⟨⟨_, hb⟩, his⟩, _⟩ := hi
    simp only [gepOkL] at hg
    simp only [checkInstEffect, checkCasWrite, poisonInits, nosyncLate, Inst.syncAtomic?, Inst.exec,
      pure_bind, bind_assoc]
    refine I.aa_bind (I.aa_opdEval b (hrg (by simp [Inst.opdTys])) hb) fun v hv => I.aa_bind (I.aa_asPtr hv) fun q hq => ?_
    refine I.aa_bind (I.aa_mapM (Pa := fun x : Nat × Opd => x ∈ is ∧ Equiv.Corr.opdL4 x.2 = true)
      (Pb := fun _ => True) (fun x hx => I.aa_bind (I.aa_opdEval x.2
          (hrg (List.mem_map.mpr ⟨(x.2, .int x.1),
            List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x, hx.1, rfl⟩), rfl⟩)) hx.2) fun w _ =>
        I.aa_bind (P := fun _ => True) ?_ fun _ _ => I.aa_pure fun _ _ _ => trivial) is
      (fun x h => ⟨h, List.all_eq_true.mp his x h⟩)) fun xs _ => ?_
    · unfold Val.asInt; split
      · split
        · exact I.aa_pure fun _ _ _ => trivial
        · exact I.aa_throw _
      · exact I.aa_throw _
    · exact I.aa_bind (I.aa_gep fl t hq xs as hg) fun r hr => I.aa_pure fun _ _ _ => .ptr _ hr
  | _ => simp [Equiv.Corr.instL4] at hi

end

end Equiv.Whole.UBFreeOracleIndepB
