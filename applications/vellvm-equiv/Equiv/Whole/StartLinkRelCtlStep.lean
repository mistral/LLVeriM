import Equiv.Whole.StartLinkStepKit
import Equiv.Whole.StartLinkRelVal
import Equiv.Ops.Vector
import Equiv.Ops.VectorElt
/-!
# StartLink R, ctl arm: value-level steps under the renaming (kit)

Relational (`RR`, StartLinkStepKit) forms of the pure value operations that F4's
non-memory instructions run (`Inst.exec`, LLVM2Lean Sem/Inst.lean): binop, icmp,
cast, select and the aggregate/vector element operations. An `ok` binop/icmp/cast result
is an int (or a vector of ints), so `renVal` fixes it; the others commute with `renVal`
(StartLinkRelVal). These feed `stepSim_stmt .ctl` (StartLinkRel.lean).
-/
open LLVM2Lean LLVM2Lean.IR FVM Equiv.Whole.StartLinkRen Equiv.Whole.StartLinkRel
open Equiv.Ops (binOp_MG_all icmp_MG_all cast_MG_all select_MG_all)
namespace Equiv.Whole.StartLinkRelCtlStep
set_option autoImplicit false

section
variable {ren : BlockId → BlockId}

theorem except_bind_ok {α β : Type} {x : Except Outcome α} {f : α → Except Outcome β} {v : β}
    (h : (x >>= f) = .ok v) : ∃ a, x = .ok a ∧ f a = .ok v := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem exRel_fix {a : Except Outcome Val} (h : ∀ v, a = .ok v → renVal ren v = v) :
    ExRel (fun v v' => v' = renVal ren v) a a := by
  cases a with
  | error e => rfl
  | ok v => exact (h v rfl).symm

theorem exRel_map (a : Except Outcome Val) :
    ExRel (fun v v' => v' = renVal ren v) a (renVal ren <$> a) := by
  cases a <;> rfl

theorem binOp_fix (op : IBinOp) (fl : IFlags) (w : Nat) (a b : Val) (v : Val)
    (h : (Val.binOp op fl w a b : Except Outcome Val) = .ok v) : renVal ren v = v := by
  have hs : ∀ (a b : Val), (Val.binOp (m := Except Outcome) op fl w a b = (do return .int w (← op.run fl (← a.asInt w) (← b.asInt w)))) ∨
      ∃ as bs, a = .vec as ∧ b = .vec bs := by
    intro a b
    cases a <;> cases b <;> first | exact .inr ⟨_, _, rfl, rfl⟩ | exact .inl rfl
  rcases hs a b with h1 | ⟨as, bs, rfl, rfl⟩
  · rw [h1] at h
    obtain ⟨x, -, h⟩ := except_bind_ok h
    obtain ⟨y, -, h⟩ := except_bind_ok h
    obtain ⟨z, -, h⟩ := except_bind_ok h
    cases h; exact renVal_int _ _
  · simp only [Val.binOp] at h
    obtain ⟨x, -, h⟩ := except_bind_ok h
    obtain ⟨y, -, h⟩ := except_bind_ok h
    split at h
    · obtain ⟨z, -, h⟩ := except_bind_ok h
      cases h; exact StartLinkRelVal.renVal_ofLanes _ _
    · cases h

theorem icmp_fix (p : ICmpPred) (s : Bool) (w : Nat) (a b : Val) (v : Val)
    (h : (Val.icmp p s w a b : Except Outcome Val) = .ok v) : renVal ren v = v := by
  have hs : ∀ (a b : Val), (Val.icmp (m := Except Outcome) p s w a b = (do return .int 1 (p.eval s (← a.asInt w) (← b.asInt w)))) ∨
      ∃ as bs, a = .vec as ∧ b = .vec bs := by
    intro a b
    cases a <;> cases b <;> first | exact .inr ⟨_, _, rfl, rfl⟩ | exact .inl rfl
  rcases hs a b with h1 | ⟨as, bs, rfl, rfl⟩
  · rw [h1] at h
    obtain ⟨x, -, h⟩ := except_bind_ok h
    obtain ⟨y, -, h⟩ := except_bind_ok h
    cases h; exact renVal_int _ _
  · simp only [Val.icmp] at h
    obtain ⟨x, -, h⟩ := except_bind_ok h
    obtain ⟨y, -, h⟩ := except_bind_ok h
    split at h
    · cases h; exact StartLinkRelVal.renVal_ofLanes _ _
    · cases h

theorem cast_fix (op : CastOp) (fl : CastFlags) (w w' : Nat) (a : Val) (v : Val)
    (h : (Val.cast op fl w w' a : Except Outcome Val) = .ok v) : renVal ren v = v := by
  cases a with
  | vec as =>
    simp only [Val.cast] at h
    obtain ⟨x, -, h⟩ := except_bind_ok h
    cases h; exact StartLinkRelVal.renVal_ofLanes _ _
  | _ =>
    simp only [Val.cast] at h
    obtain ⟨x, -, h⟩ := except_bind_ok h
    cases h; exact renVal_int _ _
end

section
variable [Who] {I : SInv} {c : Cut} {k : Off} {δ : Nat} {startFn : FnId} {oU oL : Orc}

omit [Who] in
theorem RR.liftExcept {α β : Type} {Rv : α → β → Prop} {a : Except Outcome α}
    {b : Except Outcome β} (h : ExRel Rv a b) :
    RR I c k δ startFn oU oL Rv (IR.liftExcept a : M α) (IR.liftExcept b) :=
  fun _ _ _ hs hI => RRAt.liftExcept h hs hI

abbrev VR (c : Cut) : Val → Val → Prop := fun v v' => v' = renVal c.ren v

omit [Who] in
theorem rr_binOp (op : IBinOp) (fl : IFlags) (w : Nat) (a b : Val) :
    RR I c k δ startFn oU oL (VR c) (Val.binOp op fl w a b : M Val)
      (Val.binOp op fl w (renVal c.ren a) (renVal c.ren b)) := by
  rw [binOp_MG_all (H := Mem), binOp_MG_all (H := Mem), StartLinkRelVal.binOp_ren]
  exact RR.liftExcept (exRel_fix (binOp_fix op fl w a b))

omit [Who] in
theorem rr_icmp (p : ICmpPred) (s : Bool) (w : Nat) (a b : Val) :
    RR I c k δ startFn oU oL (VR c) (Val.icmp p s w a b : M Val)
      (Val.icmp p s w (renVal c.ren a) (renVal c.ren b)) := by
  rw [icmp_MG_all (H := Mem), icmp_MG_all (H := Mem), StartLinkRelVal.icmp_ren]
  exact RR.liftExcept (exRel_fix (icmp_fix p s w a b))

omit [Who] in
theorem rr_cast (op : CastOp) (fl : CastFlags) (w w' : Nat) (a : Val) :
    RR I c k δ startFn oU oL (VR c) (Val.cast op fl w w' a : M Val)
      (Val.cast op fl w w' (renVal c.ren a)) := by
  rw [cast_MG_all (H := Mem), cast_MG_all (H := Mem), StartLinkRelVal.cast_ren]
  exact RR.liftExcept (exRel_fix (cast_fix op fl w w' a))

omit [Who] in
theorem rr_select (t : Ty) (x a b : Val) :
    RR I c k δ startFn oU oL (VR c) (Val.select t x a b : M Val)
      (Val.select t (renVal c.ren x) (renVal c.ren a) (renVal c.ren b)) := by
  rw [select_MG_all (H := Mem), select_MG_all (H := Mem), StartLinkRelVal.select_ren]
  exact RR.liftExcept (exRel_map _)

omit [Who] in
theorem rr_extractValue (a : Val) (is : List Nat) :
    RR I c k δ startFn oU oL (VR c) (Val.extractValue a is : M Val)
      (Val.extractValue (renVal c.ren a) is) := by
  rw [Equiv.Ops.extractValue_MG (H := Mem), Equiv.Ops.extractValue_MG (H := Mem),
    StartLinkRelVal.extractValue_ren]
  exact RR.liftExcept (exRel_map _)

omit [Who] in
theorem rr_insertValue (a e : Val) (is : List Nat) :
    RR I c k δ startFn oU oL (VR c) (Val.insertValue a e is : M Val)
      (Val.insertValue (renVal c.ren a) (renVal c.ren e) is) := by
  rw [Equiv.Ops.insertValue_MG (H := Mem), Equiv.Ops.insertValue_MG (H := Mem),
    StartLinkRelVal.insertValue_ren]
  exact RR.liftExcept (exRel_map _)

omit [Who] in
theorem rr_extractElement (t : Ty) (w : Nat) (a j : Val) :
    RR I c k δ startFn oU oL (VR c) (Val.extractElement t w a j : M Val)
      (Val.extractElement t w (renVal c.ren a) (renVal c.ren j)) := by
  rw [Equiv.Ops.extractElement_MG (H := Mem), Equiv.Ops.extractElement_MG (H := Mem),
    StartLinkRelVal.extractElement_ren]
  exact RR.liftExcept (exRel_map _)

omit [Who] in
theorem rr_insertElement (t : Ty) (w : Nat) (a e j : Val) :
    RR I c k δ startFn oU oL (VR c) (Val.insertElement t w a e j : M Val)
      (Val.insertElement t w (renVal c.ren a) (renVal c.ren e) (renVal c.ren j)) := by
  rw [Equiv.Ops.insertElement_MG (H := Mem), Equiv.Ops.insertElement_MG (H := Mem),
    StartLinkRelVal.insertElement_ren]
  exact RR.liftExcept (exRel_map _)

omit [Who] in
theorem rr_shuffle (t : Ty) (a b : Val) (mask : List (Option Nat)) :
    RR I c k δ startFn oU oL (VR c) (Val.shuffle t a b mask : M Val)
      (Val.shuffle t (renVal c.ren a) (renVal c.ren b) mask) := by
  rw [Equiv.Ops.shuffle_MG (H := Mem), Equiv.Ops.shuffle_MG (H := Mem),
    StartLinkRelVal.shuffle_ren]
  exact RR.liftExcept (exRel_map _)
end

section
variable [Who] {I : SInv} {c : Cut} {k : Off} {δ : Nat} {startFn : FnId} {oU oL : Orc}

/-- The body of `fnStep`'s plain-instruction arm (Step.lean:1178-1183), up to the frame. -/
def instBody (cfg : SemCfg) (m : Module) (fn : Func) (l : Label) (ρ : Env) (i : Inst) : M Val := do
  let (ur, pz) ← checkInstEffect ρ i
  let v ← i.exec ρ ur cfg.fp (i.i2pSlice fn l) m.target
  checkCasWrite ρ i v
  poisonInits pz
  nosyncLate m i
  return v

private theorem icmp_w (p : ICmpPred) (sg : Bool) (t : Ty) (ht : Equiv.Corr.intOrVecL t = true) :
    ∃ w, ∀ x y : Val, icmpVal (H := Mem) p sg t x y = Val.icmp p sg w x y := by
  cases t with
  | int w => exact ⟨w, fun _ _ => rfl⟩
  | vec n e =>
    cases e with
    | int w => exact ⟨w, fun _ _ => rfl⟩
    | _ => simp [Equiv.Corr.intOrVecL, Equiv.Corr.intTyL, Equiv.Corr.vecIntL] at ht
  | _ => simp [Equiv.Corr.intOrVecL, Equiv.Corr.intTyL, Equiv.Corr.vecIntL] at ht

/-- **A non-memory, non-call, non-`gep` F4 instruction's body is related under the renaming**:
the operands are read renamed (`rr_opdEval`), the value operation commutes with `renVal`. -/
theorem rr_instBody (cfg : SemCfg) (mU mL : Module) (fn : Func) (l : Label) {ρU ρL : Env}
    (hρ : ρL = ρU.map (renVal c.ren)) (ha : Bool) (i : Inst)
    (hi : Equiv.Corr.instL4 false ha i = true) (hc : instCls i = .ctl)
    (hgep : ∀ fl t b is as, i ≠ .gep fl t b is as)
    (hG : ∀ o ∈ i.opdTys.map Prod.fst, opdG c.g o = true) :
    RR I c k δ startFn oU oL (VR c) (instBody cfg mU fn l ρU i)
      (instBody cfg mL fn l ρL i) := by
  have E := fun (o : Opd) (h4 : Equiv.Corr.opdL4 o = true) (hg : opdG c.g o = true) =>
    rr_opdEval (I := I) (k := k) (δ := δ) (startFn := startFn) (oU := oU) (oL := oL) hρ o h4 hg
  cases i with
  | bin op fl w a b n =>
    simp only [Equiv.Corr.instL4, Bool.and_eq_true] at hi
    simp only [instBody, checkInstEffect, checkCasWrite, poisonInits, nosyncLate, Inst.syncAtomic?,
      Inst.exec, pure_bind, bind_pure, bind_assoc]
    exact RR.bind (E a hi.1 (hG _ (by simp [Inst.opdTys]))) fun va _ hva =>
      RR.bind (E b hi.2 (hG _ (by simp [Inst.opdTys]))) fun vb _ hvb => by
        subst hva hvb; exact rr_binOp op fl w va vb
  | icmp p sg t a b =>
    simp only [Equiv.Corr.instL4, Bool.and_eq_true] at hi
    obtain ⟨⟨ht, ha⟩, hb⟩ := hi
    obtain ⟨w, hw⟩ := icmp_w p sg t ht
    simp only [instBody, checkInstEffect, checkCasWrite, poisonInits, nosyncLate, Inst.syncAtomic?,
      Inst.exec, pure_bind, bind_pure, bind_assoc, hw]
    exact RR.bind (E a ha (hG _ (by simp [Inst.opdTys]))) fun va _ hva =>
      RR.bind (E b hb (hG _ (by simp [Inst.opdTys]))) fun vb _ hvb => by
        subst hva hvb; exact rr_icmp p sg w va vb
  | select ct t cc a b =>
    simp only [Equiv.Corr.instL4, Bool.and_eq_true] at hi
    obtain ⟨⟨⟨⟨_, _⟩, hc'⟩, ha⟩, hb⟩ := hi
    simp only [instBody, checkInstEffect, checkCasWrite, poisonInits, nosyncLate, Inst.syncAtomic?,
      Inst.exec, pure_bind, bind_pure, bind_assoc]
    exact RR.bind (E cc hc' (hG _ (by simp [Inst.opdTys]))) fun vc _ hvc =>
      RR.bind (E a ha (hG _ (by simp [Inst.opdTys]))) fun va _ hva =>
      RR.bind (E b hb (hG _ (by simp [Inst.opdTys]))) fun vb _ hvb => by
        subst hvc hva hvb; exact rr_select t vc va vb
  | extractValue t a is =>
    simp only [Equiv.Corr.instL4, Bool.and_eq_true] at hi
    simp only [instBody, checkInstEffect, checkCasWrite, poisonInits, nosyncLate, Inst.syncAtomic?,
      Inst.exec, pure_bind, bind_pure, bind_assoc]
    exact RR.bind (E a hi.2 (hG _ (by simp [Inst.opdTys]))) fun va _ hva => by
      subst hva; exact rr_extractValue va is
  | insertValue t a et e is =>
    simp only [Equiv.Corr.instL4, Bool.and_eq_true] at hi
    obtain ⟨⟨⟨_, ha⟩, _⟩, he⟩ := hi
    simp only [instBody, checkInstEffect, checkCasWrite, poisonInits, nosyncLate, Inst.syncAtomic?,
      Inst.exec, pure_bind, bind_pure, bind_assoc]
    exact RR.bind (E a ha (hG _ (by simp [Inst.opdTys]))) fun va _ hva =>
      RR.bind (E e he (hG _ (by simp [Inst.opdTys]))) fun ve _ hve => by
        subst hva hve; exact rr_insertValue va ve is
  | extractElement t a iw j =>
    simp only [Equiv.Corr.instL4, Bool.and_eq_true] at hi
    obtain ⟨⟨_, ha⟩, hj⟩ := hi
    simp only [instBody, checkInstEffect, checkCasWrite, poisonInits, nosyncLate, Inst.syncAtomic?,
      Inst.exec, pure_bind, bind_pure, bind_assoc]
    exact RR.bind (E a ha (hG _ (by simp [Inst.opdTys]))) fun va _ hva =>
      RR.bind (E j hj (hG _ (by simp [Inst.opdTys]))) fun vj _ hvj => by
        subst hva hvj; exact rr_extractElement t iw va vj
  | insertElement t a e iw j =>
    simp only [Equiv.Corr.instL4, Bool.and_eq_true] at hi
    obtain ⟨⟨⟨_, ha⟩, he⟩, hj⟩ := hi
    simp only [instBody, checkInstEffect, checkCasWrite, poisonInits, nosyncLate, Inst.syncAtomic?,
      Inst.exec, pure_bind, bind_pure, bind_assoc]
    exact RR.bind (E a ha (hG _ (by simp [Inst.opdTys]))) fun va _ hva =>
      RR.bind (E e he (hG _ (by simp [Inst.opdTys]))) fun ve _ hve =>
      RR.bind (E j hj (hG _ (by simp [Inst.opdTys]))) fun vj _ hvj => by
        subst hva hve hvj; exact rr_insertElement t iw va ve vj
  | shuffleVector t a b mask =>
    simp only [Equiv.Corr.instL4, Bool.and_eq_true] at hi
    obtain ⟨⟨_, ha⟩, hb⟩ := hi
    simp only [instBody, checkInstEffect, checkCasWrite, poisonInits, nosyncLate, Inst.syncAtomic?,
      Inst.exec, pure_bind, bind_pure, bind_assoc]
    exact RR.bind (E a ha (hG _ (by simp [Inst.opdTys]))) fun va _ hva =>
      RR.bind (E b hb (hG _ (by simp [Inst.opdTys]))) fun vb _ hvb => by
        subst hva hvb; exact rr_shuffle t.vecElt va vb mask
  | cast op fl src dst a =>
    simp only [Equiv.Corr.instL4, Bool.and_eq_true, decide_eq_true_eq] at hi
    obtain ⟨⟨⟨hop, hs⟩, hd'⟩, ha⟩ := hi
    simp only [instBody, checkInstEffect, checkCasWrite, poisonInits, nosyncLate, Inst.syncAtomic?,
      Inst.exec, pure_bind, bind_pure, bind_assoc]
    have hpr : ∀ (ρ : Env) (v : Val),
        provRes (H := Mem) ρ (Inst.i2pSlice fn l (.cast op fl src dst a)) v = pure v := by
      intro ρ v
      rcases hop with rfl | rfl | rfl <;> rfl
    simp only [hpr, bind_pure]
    refine RR.bind (E a ha (hG _ (by simp [Inst.opdTys]))) fun va _ hva => ?_
    subst hva
    rcases hop with rfl | rfl | rfl <;> (simp only [castVal]; split) <;>
      first | exact rr_cast _ _ _ _ va | exact RR.throw _
  | gep fl t b is as => exact absurd rfl (hgep fl t b is as)
  | call cl =>
    simp only [instCls] at hc
    split at hc <;> cases hc
  | _ => simp_all [Equiv.Corr.instL4, instCls]
end
section
variable [Who] {I : SInv} {c : Cut} {k : Off} {δ : Nat} {startFn : FnId} {oU oL : Orc}

omit [Who] in
private theorem Cut.le_ren' (c : Cut) (b : Nat) : b ≤ c.ren b := by
  unfold Cut.ren
  split <;> (try split) <;> (try split) <;> (try split) <;> omega

omit [Who] in
/-- Only the null block renames to the null block. -/
theorem Cut.ren_eq_zero_iff (c : Cut) (b : BlockId) : c.ren b = 0 ↔ b = 0 := by
  constructor
  · intro h; have := Cut.le_ren' c b; rw [h] at this; exact Nat.le_zero.mp this
  · rintro rfl; exact Cut.ren_zero c

/-- `blockSize?` (Gep.lean:96) reads the block's meta size, which `MemRen.meta_rel` keeps. -/
theorem rr_blockSize (b : BlockId) :
    RR I c k δ startFn oU oL (fun x y => y = x) (blockSize? b : M (Option Nat)) (blockSize? (c.ren b)) := by
  have e : ∀ b, (blockSize? b : M (Option Nat)) = memRead (fun m => .ok ((m.meta? b).map (·.size))) := by
    intro b; rw [blockSize?_mem]; apply SemM.ext; intro o s; rw [run_memRead_at]; rfl
  rw [e, e]
  intro Z sU sL hs hI
  refine RRAt.memRead ?_ hs hI
  show (Option.map (·.size) (sL.mem.meta? (c.ren b))) = Option.map (·.size) (sU.mem.meta? b)
  rcases hs.mem.meta_rel b with ⟨h1, h2⟩ | ⟨k1, k2, h1, h2, h3⟩
  · rw [h1, h2]
  · rw [h1, h2]; simp [h3.size]

/-- **`gep` under the renaming** (LLVM2Lean Sem/Gep.lean), off a base with provenance or
poison, under `NoWrapGep`'s flag condition `hg` (inbounds, or neither nusw nor nuw), so the
`blockAddr?` branch (Gep.lean:204-211) is unreachable. The noprov base is excluded by `hp`. -/
theorem rr_gep (fl : GepFlags) (t : Ty) (p : PPtr) (hp : ∀ a r s st, p ≠ .noprov a r s st)
    (idxs : List ((w : Nat) × PVal w)) (as : AddrSpace)
    (hg : (fl.inbounds || !(fl.nusw || fl.nuw)) = true) :
    RR I c k δ startFn oU oL (fun q q' => q' = renPPtr c.ren q)
      (gep fl t p idxs as : M PPtr) (gep fl t (renPPtr c.ren p) idxs as) := by
  unfold gep
  split
  case h_2 => exact RR.pure rfl
  rename_i bits _
  dsimp only
  by_cases h1 : ((fl.inbounds || fl.nusw) && !bits.all fun x => x.snd.fst) = true
  · rw [ite_eq_left h1, ite_eq_left h1]; exact RR.pure rfl
  rw [ite_eq_right h1, ite_eq_right h1]
  by_cases h2 : (fl.nuw && !bits.all fun x => x.snd.snd) = true
  · rw [ite_eq_left h2, ite_eq_left h2]; exact RR.pure rfl
  rw [ite_eq_right h2, ite_eq_right h2]
  refine RR.bind (Rv := fun x y => y = x) ?_ fun ts ts' hts => ?_
  · rw [Equiv.Ops.gepTerms_eq]; exact RR.liftExcept (by cases Equiv.Ops.termsE _ _ <;> rfl)
  subst hts
  refine RR.bind (Rv := fun x y => y = x) ?_ fun us us' hus => ?_
  · rw [Equiv.Ops.gepTerms_eq]; exact RR.liftExcept (by cases Equiv.Ops.termsE _ _ <;> rfl)
  subst hus
  refine RR.ite (fun _ => RR.pure rfl) fun h3 => ?_
  rcases p with q | ⟨a, r, sole, st⟩ | _
  rotate_right
  · exact RR.pure rfl
  rotate_right
  · exact absurd rfl (hp _ _ _ _)
  dsimp only [renPPtr, renPtr]
  refine RR.ite (fun _ => RR.pure rfl) fun h4 => ?_
  by_cases hb : q.blk = 0
  · have hb' : c.ren q.blk = 0 := (Cut.ren_eq_zero_iff c _).2 hb
    rw [ite_eq_left hb, ite_eq_left hb']
    refine RR.ite (fun _ => ?_) (fun _ => ?_)
    · dsimp only [unsupported]
      refine RR.bind (Rv := fun (_ : Unit) (_ : Unit) => True) (RR.throw _) fun _ _ _ => ?_
      exact RR.ite (fun _ => RR.pure rfl) (fun _ => RR.pure rfl)
    · exact RR.ite (fun _ => RR.pure rfl) (fun _ => RR.pure rfl)
  have hb' : c.ren q.blk ≠ 0 := fun h => hb ((Cut.ren_eq_zero_iff c _).1 h)
  rw [ite_eq_right hb, ite_eq_right hb']
  refine RR.bind (rr_blockSize q.blk) fun sz sz' hsz => ?_
  subst hsz
  rcases sz' with _ | sz
  · exact RR.pure rfl
  dsimp only
  refine RR.ite (fun _ => RR.pure rfl) fun h5 => ?_
  refine RR.ite (fun _ => RR.pure rfl) fun h6 => ?_
  exfalso
  have hi : fl.inbounds = false := by simpa using h6
  simp only [hi, Bool.false_or, Bool.not_eq_true', Bool.or_eq_false_iff] at hg
  simp [hi, hg.1, hg.2] at h4
end

/-- A value that is not a pointer without provenance at the top. -/
def TopNP (v : Val) : Prop := ∀ a r s st, v ≠ .ptr (.noprov a r s st)

theorem topNP_fill (l : Leaves) (hl : ∀ a r s st, l.ptr ≠ .noprov a r s st) :
    ∀ t : Ty, TopNP (Val.fill l t) := by
  intro t a r s st h
  cases t <;> simp [Val.fill] at h
  exact hl _ _ _ _ h

section
variable [Who] {I : SInv} {c : Cut} {k : Off} {δ : Nat} {startFn : FnId} {oU oL : Orc}

omit [Who] in
/-- Strengthen an `RR` by a property every `ok` result of the unlinked side has. -/
theorem RR.post {α β : Type} {Rv : α → β → Prop} {x : M α} {y : M β} {P : α → Prop}
    (h : RR I c k δ startFn oU oL Rv x y)
    (hP : ∀ s l v t, x.run oU s = .ret l (.ok v, t) → P v) :
    RR I c k δ startFn oU oL (fun a b => Rv a b ∧ P a) x y := by
  intro Z sU sL hs hI
  refine ⟨fun l r t hx => ?_, (h Z sU sL hs hI).2⟩
  obtain ⟨Z', r', t', hy, hR, hs', hI'⟩ := (h Z sU sL hs hI).1 l r t hx
  refine ⟨Z', r', t', hy, ?_, hs', hI'⟩
  cases r <;> cases r' <;> simp only [ExRel] at hR ⊢
  all_goals first | exact ⟨hR, hP _ _ _ _ hx⟩ | exact hR | exact hR.elim

theorem rr_opdEval_np {ρU ρL : Env} (hρ : ρL = ρU.map (renVal c.ren))
    (hnp : ∀ (l : Nat) (v : Val), ρU[l]? = some v → TopNP v) (o : Opd) (h4 : Equiv.Corr.opdL4 o = true)
    (hg : opdG c.g o = true) :
    RR I c k δ startFn oU oL (fun v v' => v' = renVal c.ren v ∧ TopNP v)
      (o.eval ρU : M Val) (o.eval ρL) := by
  refine RR.post (rr_opdEval hρ o h4 hg) ?_
  intro s l v t hx
  cases o with
  | loc lvl =>
    cases hv : ρU[lvl]? with
    | some w =>
      rw [Opd.eval_loc hv, SemM.run_pure] at hx; cases hx; exact hnp _ _ hv
    | none => simp only [Opd.eval, hv] at hx; cases hx
  | const cst =>
    rw [Opd.eval_const] at hx
    cases cst with
    | int w x => rw [Const.eval_int, SemM.run_pure] at hx; cases hx; intro _ _ _ _ h; cases h
    | null as => rw [Const.eval_null, SemM.run_pure] at hx; cases hx; intro _ _ _ _ h; cases h
    | poison t =>
      rw [Const.eval_poison, SemM.run_pure] at hx; cases hx
      exact topNP_fill _ (fun _ _ _ _ h => by cases h) t
    | undef t =>
      rw [Const.eval_undef, SemM.run_pure] at hx; cases hx
      exact topNP_fill _ (fun _ _ _ _ h => by cases h) t
    | zero t =>
      rw [Const.eval_zero, SemM.run_pure] at hx; cases hx
      exact topNP_fill _ (fun _ _ _ _ h => by cases h) t
    | global g as =>
      have hA : (getAddrs : M Addrs).run oU s = .ret [] (.ok s.addrs, s) := rfl
      rw [Const.eval, SemM.run_bind_ok hA] at hx
      cases hq : s.addrs.globals[g]? with
      | none => simp [hq, addrOf, throwIllFormed] at hx; cases hx
      | some q =>
        simp only [hq, addrOf, SemM.run_pure] at hx; cases hx; intro _ _ _ _ h; cases h
    | vec t cs =>
      rw [Const.eval, SemM.run_bind] at hx
      cases h1 : (Const.evalList cs : M (List Val)).run oU s with
      | div d => rw [h1] at hx; cases hx
      | ret l1 p =>
        obtain ⟨r1, s1⟩ := p
        rw [h1] at hx
        cases r1 <;> simp at hx
        obtain ⟨-, rfl, -⟩ := hx; intro _ _ _ _ h; cases h
    | arr t cs =>
      rw [Const.eval, SemM.run_bind] at hx
      cases h1 : (Const.evalList cs : M (List Val)).run oU s with
      | div d => rw [h1] at hx; cases hx
      | ret l1 p =>
        obtain ⟨r1, s1⟩ := p
        rw [h1] at hx
        cases r1 <;> simp at hx
        obtain ⟨-, rfl, -⟩ := hx; intro _ _ _ _ h; cases h
    | struct pk cs =>
      rw [Const.eval, SemM.run_bind] at hx
      cases h1 : (Const.evalList cs : M (List Val)).run oU s with
      | div d => rw [h1] at hx; cases hx
      | ret l1 p =>
        obtain ⟨r1, s1⟩ := p
        rw [h1] at hx
        cases r1 <;> simp at hx
        obtain ⟨-, rfl, -⟩ := hx; intro _ _ _ _ h; cases h
    | _ => simp [Equiv.Corr.opdL4, Equiv.Corr.constL4] at h4

omit [Who] in
theorem rr_asPtr (v : Val) (hv : TopNP v) :
    RR I c k δ startFn oU oL (fun q q' => q' = renPPtr c.ren q ∧ ∀ a r s st, q ≠ .noprov a r s st)
      (Val.asPtr v : M PPtr) (Val.asPtr (renVal c.ren v)) := by
  cases v with
  | ptr q =>
    rw [renVal_ptr, Val.asPtr_ptr, Val.asPtr_ptr]
    exact RR.pure ⟨rfl, fun a r s st h => hv a r s st (by rw [h])⟩
  | _ => simp only [Val.asPtr, renVal_int, renVal_byte, renVal_vec, renVal_agg, renVal_unit,
      throwIllFormed]; exact RR.throw _

omit [Who] in
theorem rr_asInt (w : Nat) (v : Val) :
    RR I c k δ startFn oU oL (fun x y => y = x) (Val.asInt w v : M (PVal w))
      (Val.asInt w (renVal c.ren v)) := by
  cases v with
  | int w' x =>
    rw [renVal_int]; simp only [Val.asInt]
    split
    · exact RR.pure rfl
    · exact RR.throw _
  | _ => simp only [Val.asInt, renVal_ptr, renVal_byte, renVal_vec, renVal_agg, renVal_unit,
      throwIllFormed]; exact RR.throw _

theorem rr_gepIdxs {ρU ρL : Env} (hρ : ρL = ρU.map (renVal c.ren)) :
    ∀ idxs : List (Nat × Opd), (∀ p ∈ idxs, Equiv.Corr.opdL4 p.2 = true ∧ opdG c.g p.2 = true) →
      RR I c k δ startFn oU oL (fun x y => y = x)
        (idxs.mapM (fun (wo : Nat × Opd) => do
          return (⟨wo.1, ← (← wo.2.eval ρU).asInt wo.1⟩ : (w : Nat) × PVal w)) : M _)
        (idxs.mapM (fun (wo : Nat × Opd) => do
          return (⟨wo.1, ← (← wo.2.eval ρL).asInt wo.1⟩ : (w : Nat) × PVal w)))
  | [], _ => by simp only [List.mapM_nil]; exact RR.pure rfl
  | (w, o) :: idxs, h => by
    have ho := h (w, o) List.mem_cons_self
    simp only [List.mapM_cons]
    refine RR.bind (Rv := fun x y => y = x) ?_ fun a b hab => ?_
    · refine RR.bind (rr_opdEval hρ o ho.1 ho.2) fun v v' hv => ?_
      subst hv
      exact RR.bind (rr_asInt w v) fun x y hxy => RR.pure (by subst hxy; rfl)
    · subst hab
      exact RR.bind (rr_gepIdxs hρ idxs fun p hp => h p (List.mem_cons_of_mem _ hp))
        fun a b hab => RR.pure (by subst hab; rfl)

/-- **A `gep` instruction's body under the renaming** (Inst.exec gep, Sem/Inst.lean:712-715),
when the unlinked registers hold no pointer without provenance at the top (`hnp`) and the flags
pass `gepOkL` (`NoWrapGepL`'s condition, `hg`). -/
theorem rr_instBody_gep (cfg : SemCfg) (mU mL : Module) (fn : Func) (l : Label) {ρU ρL : Env}
    (hρ : ρL = ρU.map (renVal c.ren))
    (hnp : ∀ (l : Nat) (v : Val), ρU[l]? = some v → TopNP v) (ha : Bool)
    (fl : GepFlags) (t : Ty) (b : Opd) (idxs : List (Nat × Opd)) (as : AddrSpace)
    (hi : Equiv.Corr.instL4 false ha (.gep fl t b idxs as) = true)
    (hg : (fl.inbounds || !(fl.nusw || fl.nuw)) = true)
    (hG : ∀ o ∈ (Inst.gep fl t b idxs as).opdTys.map Prod.fst, opdG c.g o = true) :
    RR I c k δ startFn oU oL (VR c) (instBody cfg mU fn l ρU (.gep fl t b idxs as))
      (instBody cfg mL fn l ρL (.gep fl t b idxs as)) := by
  simp only [Equiv.Corr.instL4, Bool.and_eq_true, List.all_eq_true] at hi
  obtain ⟨⟨⟨_, hb⟩, hidx⟩, _⟩ := hi
  simp only [instBody, checkInstEffect, checkCasWrite, poisonInits, nosyncLate, Inst.syncAtomic?,
    Inst.exec, pure_bind, bind_assoc]
  refine RR.bind (rr_opdEval_np hρ hnp b hb (hG _ (by simp [Inst.opdTys]))) fun v v' hv => ?_
  obtain ⟨rfl, hv⟩ := hv
  refine RR.bind (rr_asPtr v hv) fun q q' hq => ?_
  obtain ⟨rfl, hq⟩ := hq
  refine RR.bind (rr_gepIdxs hρ idxs fun p hp => ⟨hidx p hp,
    hG _ (by simp only [Inst.opdTys, List.map_cons, List.map_map, List.mem_cons, List.mem_map]
             exact .inr ⟨p, hp, rfl⟩)⟩) fun xs xs' his => ?_
  subst xs'
  exact RR.bind (rr_gep fl t q hq xs as hg) fun r r' hr => RR.pure (by subst hr; simp [VR])

end

/-! ## Terminator pieces: jumps and branch conditions -/

section
variable [Who] {I : SInv} {c : Cut} {k : Off} {δ : Nat} {startFn : FnId} {oU oL : Orc}

omit [Who] in
theorem jump_map (f : Val → Val) (ρ : Env) (n : Nat) (vs : List Val) :
    Env.jump (ρ.map f) n (vs.map f) = (Env.jump ρ n vs).map f := by
  simp [Env.jump, Array.map_append]

theorem rr_takeJump (fn : Func) (fr : FnFrame) {ρU ρL : Env} (hρ : ρL = ρU.map (renVal c.ren))
    (j : Jump) (hj : ∀ o ∈ j.args, Equiv.Corr.opdL4 o = true ∧ opdG c.g o = true) :
    RR I c k δ startFn oU oL (fun x y => y = renCallFrame c.ren x)
      (takeJump fn fr ρU [] [] j : M CallFrame) (takeJump fn (renFnFrame c.ren fr) ρL [] [] j) := by
  simp only [takeJump]
  refine RR.bind (Rv := fun x y => y = x) ?_ fun b b' hb => ?_
  · simp only [Func.block?]; split
    · exact RR.pure rfl
    · exact RR.throw _
  subst hb
  have hρ' : ρL ++ ([] : List Val).toArray = (ρU ++ ([] : List Val).toArray).map (renVal c.ren) := by
    simp [hρ]
  refine RR.bind (rr_opdEvalList hρ' j.args hj) fun vs vs' hvs => RR.pure ?_
  subst hvs hρ
  simp [renCallFrame, renFnFrame, jump_map, renLate]

omit [Who] in
theorem rr_asCond (w : Nat) (why : String) (v : Val) :
    RR I c k δ startFn oU oL (fun x y => y = x) (Val.asCond w why v : M (BitVec w))
      (Val.asCond w why (renVal c.ren v)) := by
  simp only [Val.asCond]
  refine RR.bind (rr_asInt w v) fun x y hxy => ?_
  subst hxy
  cases y with
  | val x => exact RR.pure rfl
  | poison => exact RR.throw _

omit [Who] in
theorem opdL4_of_opdL (o : Opd) (h : Equiv.Corr.opdL o = true) :
    Equiv.Corr.opdL4 o = true ∧ ∀ n, opdG n o = true := by
  cases o with
  | loc _ => simp [Equiv.Corr.opdL4, opdG]
  | const cst =>
    cases cst with
    | undef t | poison t =>
      cases t <;> simp_all [Equiv.Corr.opdL, Equiv.Corr.opdL4, Equiv.Corr.constL4, opdG, constG,
        Equiv.Corr.tyL3]
    | _ => simp_all [Equiv.Corr.opdL, Equiv.Corr.opdL4, Equiv.Corr.constL4, opdG, constG]

end
end Equiv.Whole.StartLinkRelCtlStep
