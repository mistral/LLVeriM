import LLVM2Lean.IR.Sound.Invariant

/-!
# Facts the checker implies (docs: reading a module, "The checker is sound")

Three properties of a module's attributes and indices that the semantics' `illFormed` checks rely
on. Each follows from `Module.wf`; the step lemmas read them per declaration, function and block
(`derefOnPtrs_decl`, `derefOnPtrs_func`, `immArgsPlain_block`, `gepSigned_block`):

* `dereferenceable(n)`, `dereferenceable_or_null(n)`, `sret` and `byval` only on a pointer
  (`Decl.derefOnPtrs`, `Call.derefOnPtrs`; checker: `ParamAttrs.okFor`): `checkDeref` is
  `illFormed` on a non-pointer;
* no `range` on an `immarg` argument of an intrinsic call (`Call.immArgsPlain`; checker:
  `Call.shapeOk`'s `immarg` clause): `immBool` is `illFormed` on poison;
* a structure index of `getelementptr` reads the same signed and unsigned (`Inst.gepSigned`,
  `Term.gepSigned`, `Const.gepSigned`; checker: `Ty.gepPathOk` over `Const.fieldIdx?`): `gepWalk`
  is `illFormed` on a negative field index.

`LLVM2Lean/Tests/IR/Sound/Gaps.lean` keeps one module per property that the checker rejects and whose
unchecked run is `illFormed`.
-/

namespace LLVM2Lean.IR.Sound

open LLVM2Lean FVM LLVM2Lean.IR

variable {m : Module}

/-! ## `dereferenceable`, `sret`, `byval` only on pointers -/


/-- The parameter and return attributes of a declaration (`ParamAttrs.derefOnPtr`). -/
def _root_.LLVM2Lean.IR.Decl.derefOnPtrs (d : Decl) : Bool :=
  (d.paramAttrs.zip d.ty.params).all (fun p => p.1.derefOnPtr p.2) && d.retAttrs.derefOnPtr d.ty.ret

/-- The argument and return attributes of a call site. -/
def _root_.LLVM2Lean.IR.Call.derefOnPtrs (c : Call) : Bool :=
  c.args.all (fun a => a.attrs.derefOnPtr a.ty) && c.retAttrs.derefOnPtr c.fty.ret

def _root_.LLVM2Lean.IR.Inst.derefOnPtrs : Inst → Bool
  | .call c => c.derefOnPtrs
  | _ => true

def _root_.LLVM2Lean.IR.Term.derefOnPtrs : Term → Bool
  | .invoke c _ _ => c.derefOnPtrs
  | _ => true

/-- The attribute rule of the checker implies the dereferenceability rule of the invariant. -/
theorem ParamAttrs.derefOnPtr_of_okFor {a : ParamAttrs} {t : Ty} (h : a.okFor t = true) :
    a.derefOnPtr t = true := by
  have h1 : ((a.deref == 0 && a.derefOrNull == 0 && a.sret.isNone && a.byval.isNone) ||
      t == .ptr) = true := by
    revert h; unfold ParamAttrs.okFor; intro h
    simp only [Bool.and_eq_true] at h
    exact h.1.1.1.1.1.1.1.1.1.1.1
  unfold ParamAttrs.derefOnPtr ParamAttrs.derefBytes
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at h1 ⊢
  rcases h1 with ⟨⟨⟨hd, hn⟩, hs⟩, hb⟩ | h
  · left; simp [hd, hn, hs, hb]
  · right; exact h

theorem Call.shapeOk_tail {c : Call} (h : Call.shapeOk m c = .ok ()) :
    c.args.all (fun a => a.attrs.okFor a.ty) = true ∧ c.retAttrs.okFor c.fty.ret = true := by
  unfold Call.shapeOk at h
  cases hcal : c.callee with
  | defined f =>
    simp only [hcal] at h
    cases hf : m.funcs[f]? with
    | none => simp [hf, fail] at h
    | some fn =>
      simp only [hf, Check.bind_eq_ok, Check.req_eq_ok, beq_iff_eq] at h
      exact ⟨h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩
  | external d =>
    simp only [hcal] at h
    cases hd : m.decls[d]? with
    | none => simp [hd, fail] at h
    | some dc =>
      simp only [hd, Check.bind_eq_ok, Check.req_eq_ok, beq_iff_eq] at h
      exact ⟨h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩
  | indirect p =>
    simp only [hcal, Check.bind_eq_ok, Check.req_eq_ok, beq_iff_eq] at h
    exact ⟨h.2.2.2.2.1, h.2.2.2.2.2.1⟩
  | intrinsic i =>
    simp only [hcal, Check.bind_eq_ok, Check.req_eq_ok, beq_iff_eq] at h
    exact ⟨h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1⟩

theorem Call.derefOnPtrs_of_shapeOk {c : Call} (h : Call.shapeOk m c = .ok ()) :
    c.derefOnPtrs = true := by
  obtain ⟨ha, hr⟩ := Call.shapeOk_tail h
  simp only [Call.derefOnPtrs, Bool.and_eq_true, List.all_eq_true]
  exact ⟨fun a ha' => ParamAttrs.derefOnPtr_of_okFor (List.all_eq_true.mp ha a ha'),
    ParamAttrs.derefOnPtr_of_okFor hr⟩

theorem Decl.derefOnPtrs_of_wf {d : Decl} (h : Decl.wf d = .ok ()) : d.derefOnPtrs = true := by
  simp only [Decl.wf, FnTy.wf, Check.bind_eq_ok, Check.req_eq_ok] at h
  have hp := h.2.2.1
  have hr := h.2.2.2.1
  simp only [Decl.derefOnPtrs, Bool.and_eq_true, List.all_eq_true]
  exact ⟨fun p hp' => ParamAttrs.derefOnPtr_of_okFor (List.all_eq_true.mp hp p hp'),
    ParamAttrs.derefOnPtr_of_okFor hr⟩

theorem Inst.shapeOk_call {c : Call} (h : Inst.shapeOk m (.call c) = .ok ()) :
    Call.shapeOk m c = .ok () := by
  simp only [Inst.shapeOk, Check.bind_eq_ok] at h; exact h.1

theorem Term.shapeOk_invoke {fn : Func} {c : Call} {n u : Jump}
    (h : Term.shapeOk m fn (.invoke c n u) = .ok ()) : Call.shapeOk m c = .ok () := by
  simp only [Term.shapeOk, Check.bind_eq_ok] at h; exact h.1

/-- The attributes of a declaration of a checked module are on pointers where they must be. -/
theorem derefOnPtrs_decl (hm : m.wf = .ok ()) {d : DeclId} {dc : Decl}
    (hd : m.decls[d]? = some dc) : dc.derefOnPtrs = true :=
  Decl.derefOnPtrs_of_wf (Module.wf_decl hm hd)

/-- The attributes of a defined function of a checked module, and of every call in it, are on
pointers where they must be. -/
theorem derefOnPtrs_func (hm : m.wf = .ok ()) {f : FnId} {fn : Func}
    (hf : m.funcs[f]? = some fn) : fn.toDecl.derefOnPtrs = true ∧
      ∀ b ∈ fn.blocks, b.insts.all Inst.derefOnPtrs = true ∧ b.term.derefOnPtrs = true := by
  refine ⟨Decl.derefOnPtrs_of_wf (Func.wf_facts (Module.wf_func hm hf)).1, fun b hb => ?_⟩
  obtain ⟨l, hl⟩ := List.mem_iff_getElem?.mp (Array.mem_toList_iff.mpr hb)
  rw [Array.getElem?_toList] at hl
  simp only [List.all_eq_true]
  refine ⟨fun i hi => ?_, ?_⟩
  · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hi
    have hs := inst_shape_ok hm hf hl hj
    cases i with
    | call c => exact Call.derefOnPtrs_of_shapeOk (Inst.shapeOk_call hs)
    | _ => rfl
  · have hs := term_shape_ok hm hf hl
    cases ht : b.term with
    | invoke c n u => rw [ht] at hs; exact Call.derefOnPtrs_of_shapeOk (Term.shapeOk_invoke hs)
    | _ => rfl

/-! ## No `range` on an `immarg` argument -/

/-- No call-site attribute that can make the argument poison (`range`, the empty range,
`nofpclass`): an `immarg` argument must stay the literal the checker requires. -/
def _root_.LLVM2Lean.IR.ParamAttrs.keepsInt (a : ParamAttrs) : Bool :=
  a.range.isNone && !a.rangeEmpty && a.nofpclass.isNone

/-- The `immarg` arguments of an intrinsic call carry no attribute that can make them poison. -/
def _root_.LLVM2Lean.IR.Call.immArgsPlain (c : Call) : Bool :=
  match c.callee with
  | .intrinsic i => i.immArgs.all fun k => c.args[k]?.all (·.attrs.keepsInt)
  | _ => true

def _root_.LLVM2Lean.IR.Inst.immArgsPlain : Inst → Bool
  | .call c => c.immArgsPlain
  | _ => true

theorem Call.immArgsPlain_of_shapeOk {c : Call} (h : Call.shapeOk m c = .ok ()) :
    c.immArgsPlain = true := by
  have hf := (Call.shapeOk_facts h).2
  unfold Call.immArgsPlain
  split
  · rename_i i hi
    rw [hi] at hf
    refine List.all_eq_true.mpr fun k hk => ?_
    have := List.all_eq_true.mp hf.2 k hk
    cases ha : c.args[k]? with
    | none => rfl
    | some a =>
      rw [ha] at this
      simp only [Option.all_some, Bool.and_eq_true] at this
      simp only [Option.all_some, ParamAttrs.keepsInt, Bool.and_eq_true]
      exact ⟨⟨this.1.1.2, this.1.2⟩, this.2⟩
  · rfl

/-- No `immarg` argument of an intrinsic call in a checked module carries a `range`. -/
theorem immArgsPlain_block (hm : m.wf = .ok ()) {f : FnId} {fn : Func} {b : Block}
    (hf : m.funcs[f]? = some fn) (hb : b ∈ fn.blocks) : b.insts.all Inst.immArgsPlain = true := by
  obtain ⟨l, hl⟩ := List.mem_iff_getElem?.mp (Array.mem_toList_iff.mpr hb)
  rw [Array.getElem?_toList] at hl
  refine List.all_eq_true.mpr fun i hi => ?_
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hi
  have hs := inst_shape_ok hm hf hl hj
  cases i with
  | call c => exact Call.immArgsPlain_of_shapeOk (Inst.shapeOk_call hs)
  | _ => rfl

/-! ## Structure indices of `getelementptr`

The semantics reads every index as a signed 64-bit value (`idx64`) and `gepWalk` is `illFormed` on
a negative structure-field index; the checker reads a field index literal through
`Const.fieldIdx?`, which accepts only a literal that reads the same signed and unsigned. `gepSigned`
asks the checker's path rule of the run-time (signed) values. -/

/-- The run-time value of an index literal (`idx64`). -/
def _root_.LLVM2Lean.IR.Const.sidx? : Const → Option Int
  | .int _ k => some (k.signExtend 64).toInt
  | _ => none

def _root_.LLVM2Lean.IR.Opd.sidx? : Opd → Option Int
  | .const c => c.sidx?
  | .loc _ => none

/-- `Ty.gepPathOk` on the run-time values of the indices. -/
def _root_.LLVM2Lean.IR.Ty.gepPathOkS : Ty → List (Option Int) → Bool
  | _, [] => true
  | .arr _ t, _ :: is => t.gepPathOkS is
  | .vec _ t, _ :: is => t.gepPathOkS is
  | .struct _ fs, some k :: is => decide (0 ≤ k) && match fs[k.toNat]? with
    | some t => t.gepPathOkS is
    | none => false
  | _, _ => false

mutual
/-- Every `getelementptr` constant expression inside the constant passes `Ty.gepPathOkS`. -/
def _root_.LLVM2Lean.IR.Const.gepSigned : Const → Bool
  | .gep _ t base idxs =>
    t.gepPathOkS ((idxs.drop 1).map Const.sidx?) && base.gepSigned && Const.gepSignedList idxs
  | .vec _ cs | .arr _ cs | .struct _ cs => Const.gepSignedList cs
  | .bin _ _ _ a b => a.gepSigned && b.gepSigned
  | .cast _ _ _ _ c => c.gepSigned
  | .int .. | .poison _ | .undef _ | .null _ | .zero _ | .global _ _ | .func _ | .extern _
  | .blockaddr .. => true
def _root_.LLVM2Lean.IR.Const.gepSignedList : List Const → Bool
  | [] => true
  | c :: cs => c.gepSigned && Const.gepSignedList cs
end

def _root_.LLVM2Lean.IR.Opd.gepSigned : Opd → Bool
  | .const c => c.gepSigned
  | .loc _ => true

def _root_.LLVM2Lean.IR.Inst.gepSigned (i : Inst) : Bool :=
  i.opdTys.all (·.1.gepSigned) && match i with
    | .gep _ t _ idxs _ => t.gepPathOkS ((idxs.drop 1).map (·.2.sidx?))
    | _ => true

def _root_.LLVM2Lean.IR.Term.gepSigned (t : Term) : Bool :=
  (t.opdTys .void).all (·.1.gepSigned) && (t.edges #[]).all fun e => e.jump.args.all Opd.gepSigned

theorem allOfTy_iff {t : Ty} {cs : List Const} :
    Const.allOfTy m t cs = true ↔ ∀ c ∈ cs, c.wf m = true ∧ c.ty = t := by
  induction cs with
  | nil => simp [Const.allOfTy]
  | cons c cs ih => simp [Const.allOfTy, ih, and_assoc]

theorem allWf_iff {cs : List Const} : Const.allWf m cs = true ↔ ∀ c ∈ cs, c.wf m = true := by
  induction cs with
  | nil => simp [Const.allWf]
  | cons c cs ih => simp [Const.allWf, ih]

theorem allInt_iff {cs : List Const} :
    Const.allInt m cs = true ↔ ∀ c ∈ cs, c.wf m = true ∧ ∃ w, c.ty = .int w := by
  induction cs with
  | nil => simp [Const.allInt]
  | cons c cs ih =>
    simp only [Const.allInt, Bool.and_eq_true, ih, List.mem_cons, forall_eq_or_imp]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨⟨h1, ?_⟩, h3⟩
      revert h2; cases c.ty <;> simp
    · rintro ⟨⟨h1, w, h2⟩, h3⟩
      exact ⟨⟨h1, by rw [h2]⟩, h3⟩

/-- The checker's path rule on the unsigned field indices gives the invariant's on the run-time
(signed) ones, when a field index is a run-time index of the same value. -/
theorem Ty.gepPathOkS_of {α : Type} (f : α → Option Nat) (g : α → Option Int)
    (hfg : ∀ x k, f x = some k → g x = some (k : Int)) :
    ∀ (l : List α) (t : Ty), t.gepPathOk (l.map f) = true → t.gepPathOkS (l.map g) = true
  | [], _, _ => by cases ‹Ty› <;> rfl
  | x :: l, t, h => by
    cases t with
    | arr _ t => exact Ty.gepPathOkS_of f g hfg l t h
    | vec _ t =>
      simp only [List.map_cons, Ty.gepPathOk, Bool.and_eq_true] at h
      exact Ty.gepPathOkS_of f g hfg l t h.2
    | struct _ fs =>
      simp only [List.map_cons] at h ⊢
      cases hx : f x with
      | none => rw [hx] at h; simp [Ty.gepPathOk] at h
      | some k =>
        rw [hx] at h
        rw [hfg x k hx]
        simp only [Ty.gepPathOk] at h
        simp only [Ty.gepPathOkS, Int.natCast_nonneg, decide_true, Bool.true_and, Int.toNat_natCast]
        split at h
        · rename_i t ht; rw [ht]; exact Ty.gepPathOkS_of f g hfg l t h
        · cases h
    | _ => simp [Ty.gepPathOk] at h

theorem Const.sidx?_of_fieldIdx? {c : Const} {k : Nat} (h : c.fieldIdx? = some k) :
    c.sidx? = some (k : Int) := by
  cases c with
  | int w x =>
    simp only [Const.fieldIdx?] at h
    split at h
    · rename_i he; cases h; simp [Const.sidx?, he.2]
    · cases h
  | _ => simp [Const.fieldIdx?] at h

theorem Opd.sidx?_of_fieldIdx? {o : Opd} {k : Nat} (h : o.fieldIdx? = some k) :
    o.sidx? = some (k : Int) := by
  cases o with
  | const c => exact Const.sidx?_of_fieldIdx? h
  | loc _ => simp [Opd.fieldIdx?] at h

mutual
theorem Const.gepSigned_of_wf : ∀ (c : Const), c.wf m = true → c.gepSigned = true
  | .gep _ t base idxs, h => by
    simp only [Const.wf, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨-, hb⟩, -⟩, hi⟩, hp⟩, -⟩ := h
    simp only [Const.gepSigned, Bool.and_eq_true]
    refine ⟨⟨Ty.gepPathOkS_of _ _ (fun _ _ => Const.sidx?_of_fieldIdx?) _ t hp,
      Const.gepSigned_of_wf base hb⟩, Const.gepSignedList_of_wf idxs fun c hc => ?_⟩
    exact ((allInt_iff (m := m)).mp hi c hc).1
  | .vec _ cs, h => by
    simp only [Const.wf, Bool.and_eq_true] at h
    exact Const.gepSignedList_of_wf cs fun c hc => ((allOfTy_iff (m := m)).mp h.2 c hc).1
  | .arr _ cs, h => by
    simp only [Const.wf, Bool.and_eq_true] at h
    exact Const.gepSignedList_of_wf cs fun c hc => ((allOfTy_iff (m := m)).mp h.2 c hc).1
  | .struct _ cs, h => by
    simp only [Const.wf] at h
    exact Const.gepSignedList_of_wf cs fun c hc => (allWf_iff (m := m)).mp h c hc
  | .bin _ _ _ a b, h => by
    simp only [Const.wf, Bool.and_eq_true] at h
    simp only [Const.gepSigned, Bool.and_eq_true]
    exact ⟨Const.gepSigned_of_wf a h.1.1.1.2, Const.gepSigned_of_wf b h.1.2⟩
  | .cast _ _ _ _ c, h => by
    simp only [Const.wf, Bool.and_eq_true] at h
    exact Const.gepSigned_of_wf c h.1.2
  | .int .., _ | .poison _, _ | .undef _, _ | .null _, _ | .zero _, _ | .global _ _, _ | .func _, _
  | .extern _, _ | .blockaddr .., _ => rfl
theorem Const.gepSignedList_of_wf : ∀ (cs : List Const), (∀ c ∈ cs, c.wf m = true) →
    Const.gepSignedList cs = true
  | [], _ => rfl
  | c :: cs, h => by
    simp only [Const.gepSignedList, Bool.and_eq_true]
    exact ⟨Const.gepSigned_of_wf c (h c (List.mem_cons_self ..)),
      Const.gepSignedList_of_wf cs fun c' hc' => h c' (List.mem_cons_of_mem _ hc')⟩
end

theorem Opd.gepSigned_of_hasTy {Γ : Ctx} {o : Opd} {t : Ty} (h : Opd.HasTy m Γ o t) :
    o.gepSigned = true := by
  cases o with
  | loc _ => rfl
  | const c => exact Const.gepSigned_of_wf c h.2.1

theorem Term.edges_jumps (t : Term) (Γ Γ' : Ctx) :
    (t.edges Γ).map (·.jump) = (t.edges Γ').map (·.jump) := by
  cases t <;> simp [Term.edges]

theorem Term.opdTys_fst (t : Term) (r r' : Ty) :
    (t.opdTys r).map (·.1) = (t.opdTys r').map (·.1) := by
  cases t with
  | ret v => cases v <;> rfl
  | _ => rfl

/-- Every `getelementptr` of a block of a checked module (instruction, or constant expression in
an operand or a jump argument) passes the checker's path rule on its run-time indices. -/
theorem gepSigned_block (hm : m.wf = .ok ()) {f : FnId} {fn : Func} {l : Label} {b : Block}
    (hf : m.funcs[f]? = some fn) (hl : fn.blocks[l]? = some b) :
    b.insts.all Inst.gepSigned = true ∧ b.term.gepSigned = true := by
  simp only [List.all_eq_true]
  refine ⟨fun i hi => ?_, ?_⟩
  · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hi
    have hops := inst_opds_typed hm hf hl hj
    simp only [Inst.gepSigned, Bool.and_eq_true, List.all_eq_true]
    refine ⟨fun p hp => Opd.gepSigned_of_hasTy (hops p hp), ?_⟩
    cases i with
    | gep _ t _ idxs _ =>
      have hs := inst_shape_ok hm hf hl hj
      simp only [Inst.shapeOk, Check.req_eq_ok, Bool.and_eq_true] at hs
      exact Ty.gepPathOkS_of _ _ (fun _ _ => Opd.sidx?_of_fieldIdx?) _ t hs.2
    | _ => rfl
  · simp only [Term.gepSigned, Bool.and_eq_true, List.all_eq_true]
    have hops := term_opds_typed hm hf hl
    refine ⟨fun p hp => ?_, fun e he => ?_⟩
    · have : p.1 ∈ (b.term.opdTys fn.ty.ret).map (·.1) := by
        rw [Term.opdTys_fst b.term fn.ty.ret .void]; exact List.mem_map_of_mem hp
      obtain ⟨q, hq, hqp⟩ := List.mem_map.mp this
      rw [← hqp]; exact Opd.gepSigned_of_hasTy (hops q hq)
    · have : e.jump ∈ (b.term.edges (fn.endCtx l)).map (·.jump) := by
        rw [Term.edges_jumps b.term (fn.endCtx l) #[]]; exact List.mem_map_of_mem he
      obtain ⟨e', he', hje⟩ := List.mem_map.mp this
      obtain ⟨t, -, -, hlen, hargs, -⟩ := jump_typed hm hf hl he'
      intro o ho
      rw [← hje] at ho
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp ho
      have hk' : k < (t.params.drop e'.extra.length).length := by
        have := (List.getElem?_eq_some_iff.mp hk).1; omega
      have hz : (o, (t.params.drop e'.extra.length)[k]) ∈
          e'.jump.args.zip (t.params.drop e'.extra.length) :=
        List.mem_iff_getElem?.mpr ⟨k, by simp [List.getElem?_zip_eq_some, hk]⟩
      exact Opd.gepSigned_of_hasTy (hargs _ hz)

end LLVM2Lean.IR.Sound
