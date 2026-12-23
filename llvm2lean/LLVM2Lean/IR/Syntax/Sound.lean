import LLVM2Lean.IR.Syntax.Wf

/-!
# Static soundness of the checker (static half; docs: reading a module, "The checker is sound")

What `Module.wf m = .ok ()` guarantees about scopes and types, stated against the dynamic
environment (`Env.Typed`) so that the semantics' type-soundness proof (no `illFormed` outcome on
a checked module) reduces to one lemma per operation:

* `Block.ctx`: the typing context before each instruction of a block, and at its terminator
  (`Func.endCtx_eq_ctx`); `Typed.step` is the invariant step for an instruction result.
* `inst_opds_typed`, `term_opds_typed`: every operand an instruction or terminator reads is in
  scope with its declared type; `inst_eval_typed`, `term_eval_typed`: under a typed environment
  and any sound operand evaluator (`OpdEval`), evaluating them succeeds with values of the
  declared types.
* `jump_typed`, `jump_eval_typed`: **the environment a well-typed jump builds has the target's
  context**: the dominator certificate makes the target's inherited context a prefix of the
  source scope (`Func.endCtx_prefix`), and the jump's values have the target's parameter types.
* `entry_typed`: the entry block's context is the function's parameter types.
* Address spaces (`Module.spacesOk`; docs: modules and global values, "Address spaces of a target"):
  every space a well-formed module writes is its target's (`Module.spaces_supported`), so **an
  x86-64 module collapses**: it writes space 0 only (`Module.x86_spaces`), every access and every
  `getelementptr` goes through space 0 (`Module.x86_access`), and it has no `addrspacecast`
  (`Module.x86_cast`); a global of a read-only space is constant (`Module.readOnly_isConst`).
* GPU constructs (`Module.gpuOk`; docs: threads and GPU launches, "GPU kernels in the front end"): a
  well-formed x86-64 module has no kernel, no global of a kind other than `plain`, no call of a GPU
  intrinsic and no `convergent` attribute (`Module.x86_noGpu`): the GPU mode adds nothing to it.
-/

namespace LLVM2Lean.IR
open FVM

/-! ## Operands -/

/-- The operand `o` has type `t` in context `Γ` (what `Opd.check` decides). -/
def Opd.HasTy (m : Module) (Γ : Ctx) (o : Opd) (t : Ty) : Prop :=
  t.sized = true ∧ match o with
    | .loc lvl => Γ[lvl]? = some t
    | .const c => c.wf m = true ∧ c.ty = t

@[simp] theorem Opd.check_eq_ok {m : Module} {Γ : Ctx} {o : Opd} {t : Ty} :
    Opd.check m Γ o t = .ok () ↔ Opd.HasTy m Γ o t := by
  unfold Opd.check Opd.HasTy
  cases o with
  | loc lvl =>
    simp only
    split <;> rename_i h <;> simp [h, and_comm]
  | const c => simp [and_comm, and_assoc]

@[simp] theorem Opd.checkAll_eq_ok {m : Module} {Γ : Ctx} {os : List (Opd × Ty)} :
    Opd.checkAll m Γ os = .ok () ↔ ∀ p ∈ os, Opd.HasTy m Γ p.1 p.2 := by
  simp [Opd.checkAll]

/-- **Scope**: a local operand that type-checks is a level of the context, of its type. -/
theorem Opd.HasTy.loc_lt {m : Module} {Γ : Ctx} {lvl : Nat} {t : Ty}
    (h : Opd.HasTy m Γ (.loc lvl) t) : lvl < Γ.size ∧ Γ[lvl]? = some t :=
  ⟨(Array.getElem?_eq_some_iff.mp h.2).1, h.2⟩

/-- A sound operand evaluator in environment `ρ`: locals are read from `ρ`, and a well-formed
constant evaluates to a value of its type. The semantics' constant evaluation discharges the
second field (it is where global and function addresses come from). -/
structure OpdEval (m : Module) (ρ : Env) (ev : Opd → Option Val) : Prop where
  loc : ∀ lvl, ev (.loc lvl) = ρ[lvl]?
  const : ∀ c, c.wf m = true → c.ty.sized = true → ∃ v, ev (.const c) = some v ∧ v.hasTy c.ty = true

/-- A well-typed operand evaluates to a value of its type. -/
theorem Opd.HasTy.eval {m : Module} {Γ : Ctx} {ρ : Env} {ev : Opd → Option Val} {o : Opd}
    {t : Ty} (h : Opd.HasTy m Γ o t) (hρ : Env.Typed Γ ρ) (hev : OpdEval m ρ ev) :
    ∃ v, ev o = some v ∧ v.hasTy t = true := by
  obtain ⟨hs, h⟩ := h
  cases o with
  | loc lvl => rw [hev.loc]; exact hρ.getElem? h
  | const c => obtain ⟨hw, rfl⟩ := h; exact hev.const c hw hs

/-! ## Lists of typed values -/

theorem Val.haveTys_append {xs ys : List Val} {ts us : List Ty} (h : Val.haveTys xs ts = true)
    (h' : Val.haveTys ys us = true) : Val.haveTys (xs ++ ys) (ts ++ us) = true := by
  induction xs generalizing ts with
  | nil => cases ts <;> simp_all [Val.haveTys]
  | cons x xs ih => cases ts <;> simp_all [Val.haveTys]

theorem Env.Typed.ofHasTys {vs : List Val} {ts : List Ty} (h : Val.haveTys vs ts = true) :
    Env.Typed ts.toArray vs.toArray := by
  induction vs generalizing ts with
  | nil => cases ts <;> simp_all [Val.haveTys]; exact Env.Typed.empty
  | cons v vs ih =>
    cases ts with
    | nil => simp [Val.haveTys] at h
    | cons t ts =>
      simp only [Val.haveTys, Bool.and_eq_true] at h
      have h1 : Env.Typed #[t] #[v] := by simpa using Env.Typed.empty.push h.1
      have := h1.append (ih h.2)
      rwa [← List.toArray_cons, ← List.toArray_cons] at this

/-- Well-typed operand lists evaluate to well-typed value lists. -/
theorem Opd.evalPairs {m : Module} {Γ : Ctx} {ρ : Env} {ev : Opd → Option Val}
    (hρ : Env.Typed Γ ρ) (hev : OpdEval m ρ ev) :
    ∀ {ps : List (Opd × Ty)}, (∀ p ∈ ps, Opd.HasTy m Γ p.1 p.2) →
      ∃ vs, ps.mapM (fun p => ev p.1) = some vs ∧ Val.haveTys vs (ps.map (·.2)) = true
  | [], _ => ⟨[], rfl, rfl⟩
  | p :: ps, h => by
    obtain ⟨v, hv, hvt⟩ := (h p (List.mem_cons_self ..)).eval hρ hev
    obtain ⟨vs, hvs, hvst⟩ := Opd.evalPairs hρ hev (ps := ps) fun q hq => h q (List.mem_cons_of_mem _ hq)
    exact ⟨v :: vs, by simp [hv, hvs], by simp [Val.haveTys, hvt, hvst]⟩

/-- The same for an operand list checked against a type list of the same length. -/
theorem Opd.evalZip {m : Module} {Γ : Ctx} {ρ : Env} {ev : Opd → Option Val}
    (hρ : Env.Typed Γ ρ) (hev : OpdEval m ρ ev) :
    ∀ {os : List Opd} {ts : List Ty}, os.length = ts.length →
      (∀ p ∈ os.zip ts, Opd.HasTy m Γ p.1 p.2) →
      ∃ vs, os.mapM ev = some vs ∧ Val.haveTys vs ts = true
  | [], [], _, _ => ⟨[], rfl, rfl⟩
  | o :: os, t :: ts, hl, h => by
    obtain ⟨v, hv, hvt⟩ := (h (o, t) (by simp)).eval hρ hev
    obtain ⟨vs, hvs, hvst⟩ := Opd.evalZip hρ hev (os := os) (ts := ts) (by simpa using hl)
      fun q hq => h q (List.mem_cons_of_mem _ hq)
    exact ⟨v :: vs, by simp [hv, hvs], by simp [Val.haveTys, hvt, hvst]⟩
  | [], _ :: _, hl, _ | _ :: _, [], hl, _ => by simp at hl

/-! ## Block contexts -/

/-- The context of a block before its instruction `j`, given its inherited context `Γ`: the
inherited levels, the parameters, the results of instructions `0 … j-1`. -/
def Block.ctx (b : Block) (Γ : Ctx) (j : Nat) : Ctx :=
  Γ ++ (b.params ++ (b.insts.take j).map Inst.resultTy).toArray

@[simp] theorem Block.ctx_zero (b : Block) (Γ : Ctx) : b.ctx Γ 0 = Γ ++ b.params.toArray := by
  simp [Block.ctx]

theorem Block.ctx_succ {b : Block} {Γ : Ctx} {j : Nat} {i : Inst} (hi : b.insts[j]? = some i) :
    b.ctx Γ (j + 1) = (b.ctx Γ j).push i.resultTy := by
  rw [← Array.toList_inj]
  simp [Block.ctx, List.take_add_one, hi]

/-- The invariant step of an instruction: pushing a value of its result type. -/
theorem Env.Typed.step {b : Block} {Γ : Ctx} {j : Nat} {i : Inst} {ρ : Env} {v : Val}
    (h : Env.Typed (b.ctx Γ j) ρ) (hi : b.insts[j]? = some i) (hv : v.hasTy i.resultTy = true) :
    Env.Typed (b.ctx Γ (j + 1)) (ρ.push v) := by
  rw [Block.ctx_succ hi]; exact h.push hv

/-- The terminator's context is the block's context after its last instruction. -/
theorem Func.endCtx_eq_ctx {fn : Func} {l : Label} {b : Block} (hb : fn.blocks[l]? = some b) :
    fn.endCtx l = b.ctx (fn.inCtx l) b.insts.length := by
  rw [Func.endCtx_eq, hb]; simp [Block.ctx, Block.localTys]

/-- The context of instruction `j`, as `Inst.wfList` checks it. -/
theorem Inst.wfList_ok {m : Module} {is : List Inst} :
    ∀ {Γ : Ctx} {k j : Nat} {i : Inst}, Inst.wfList m Γ k is = .ok () →
      is[j]? = some i → Inst.wf m (Γ ++ ((is.take j).map Inst.resultTy).toArray) i = .ok () := by
  induction is with
  | nil => intro _ _ _ _ _ hi; simp at hi
  | cons i' is ih =>
    intro Γ k j i h hi
    simp only [Inst.wfList, Check.bind_eq_ok, Check.at_eq_ok] at h
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi; simpa using h.1
    | succ j =>
      have := ih h.2 (by simpa using hi)
      have e : Γ.push i'.resultTy ++ ((is.take j).map Inst.resultTy).toArray =
          Γ ++ (((i' :: is).take (j + 1)).map Inst.resultTy).toArray := by
        rw [← Array.toList_inj]; simp
      rwa [e] at this

/-! ## The dominator certificate gives prefix contexts -/

/-- **Dominance is a prefix**: the end context of an ancestor in the claimed dominator tree is a
prefix of the descendant's. -/
theorem Func.endCtx_prefix {fn : Func} {a : Label} (b : Label) (h : fn.dominates a b = true) :
    ∃ δ, fn.endCtx b = fn.endCtx a ++ δ := by
  rw [Func.dominates] at h
  by_cases hab : a = b
  · subst hab; exact ⟨#[], by simp⟩
  · simp only [Bool.or_eq_true, beq_iff_eq, hab, false_or] at h
    split at h
    · rename_i p hp
      by_cases hpb : p < b
      · simp only [hpb, ↓reduceIte] at h
        obtain ⟨δ, hδ⟩ := Func.endCtx_prefix p h
        refine ⟨δ ++ ((fn.blocks[b]?.map Block.localTys).getD []).toArray, ?_⟩
        rw [Func.endCtx_eq, Func.inCtx, hp]
        simp only [hpb, ↓reduceIte, hδ, Array.append_assoc]
      · simp [hpb] at h
    · cases h
termination_by b
decreasing_by all_goals omega

/-- The edges of a terminator read in an extension of its scope. -/
theorem Term.edges_ctx {Γ : Ctx} {t : Term} {e : Edge} (he : e ∈ t.edges Γ) :
    ∃ δ, e.ctx = Γ ++ δ := by
  cases t with
  | br j => simp [Term.edges] at he; subst he; exact ⟨#[], by simp⟩
  | condBr c t f => simp [Term.edges] at he; rcases he with rfl | rfl <;> exact ⟨#[], by simp⟩
  | switch w c d cs =>
    simp [Term.edges] at he; rcases he with rfl | ⟨_, _, _, rfl⟩ <;> exact ⟨#[], by simp⟩
  | invoke c n u =>
    simp [Term.edges] at he
    rcases he with rfl | rfl
    · exact ⟨#[c.fty.ret], by simp⟩
    · exact ⟨#[], by simp⟩
  | indirectbr a ts => simp [Term.edges] at he; obtain ⟨_, _, rfl⟩ := he; exact ⟨#[], by simp⟩
  | ret | resume | unreachable => simp [Term.edges] at he

/-! ## Unpacking the checker -/

theorem Module.wf_func {m : Module} {f : FnId} {fn : Func} (hm : m.wf = .ok ())
    (hf : m.funcs[f]? = some fn) : Func.wf m fn = .ok () := by
  simp only [Module.wf, Check.bind_eq_ok, Check.allOk_eq_ok] at hm
  have := hm.2.2.1 (fn, f) (List.mem_zipIdx_iff_getElem?.mpr (by simpa using hf))
  simpa using this

theorem Module.wf_decl {m : Module} {d : DeclId} {dc : Decl} (hm : m.wf = .ok ())
    (hd : m.decls[d]? = some dc) : Decl.wf dc = .ok () := by
  simp only [Module.wf, Check.bind_eq_ok, Check.allOk_eq_ok] at hm
  have := hm.2.1 (dc, d) (List.mem_zipIdx_iff_getElem?.mpr (by simpa using hd))
  simpa using this

theorem Module.wf_global {m : Module} {g : Global} (hm : m.wf = .ok ()) (hg : g ∈ m.globals.toList) :
    Global.wf m g = .ok () := by
  simp only [Module.wf, Check.bind_eq_ok, Check.allOk_eq_ok] at hm
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hg
  have := hm.1 (g, k) (List.mem_zipIdx_iff_getElem?.mpr (by simpa using hk))
  simpa using this

/-- What the checker establishes for a global: a sized type, and an initialiser, if any, that is
a well-formed constant of that type. -/
theorem Global.wf_facts {m : Module} {g : Global} (h : Global.wf m g = .ok ()) :
    g.ty.sized = true ∧ ∀ c, g.init = some c → c.wf m = true ∧ c.ty = g.ty := by
  simp only [Global.wf, Check.bind_eq_ok, Check.req_eq_ok] at h
  refine ⟨h.1, fun c hc => ?_⟩
  have := h.2.1
  rw [hc] at this
  simpa using this

/-- What the checker establishes for a declaration's attributes and type. -/
theorem Decl.wf_facts {d : Decl} (h : Decl.wf d = .ok ()) :
    d.paramAttrs.length ≤ d.ty.params.length ∧ (d.ty.ret.sized = true ∨ d.ty.ret = .void) := by
  simp only [Decl.wf, FnTy.wf, Check.bind_eq_ok, Check.req_eq_ok, decide_eq_true_eq,
    Bool.or_eq_true, beq_iff_eq] at h
  exact ⟨h.2.1, h.1.2⟩

/-- What the checker establishes for a definition's declaration: its checks, and a `va_start`
only in a variadic definition. -/
theorem Func.wf_facts {m : Module} {fn : Func} (h : Func.wf m fn = .ok ()) :
    Decl.wf fn.toDecl = .ok () ∧ (fn.ty.varargs || !fn.callsVaStart) = true := by
  simp only [Func.wf, Check.bind_eq_ok, Check.req_eq_ok] at h
  exact ⟨h.1, h.2.1⟩

/-- The checks of `Call.shapeOk` that do not depend on the callee. -/
def Call.tailOk (c : Call) : Prop :=
  (if c.fty.varargs then c.fty.params.length ≤ c.args.length
   else c.fty.params.length = c.args.length) ∧
  (c.args.take c.fty.params.length).map (·.ty) = c.fty.params

/-- What the checker establishes for a call: the callee agrees with the call's function type, the
number of arguments fits it, and the arguments for its parameters have their types. -/
theorem Call.shapeOk_facts {m : Module} {c : Call} (h : Call.shapeOk m c = .ok ()) :
    c.tailOk ∧
    match c.callee with
    | .defined f => ∃ fn, m.funcs[f]? = some fn ∧ fn.ty = c.fty
    | .external d => ∃ dc, m.decls[d]? = some dc ∧ dc.ty = c.fty
    | .intrinsic i => i.sigOk c.fty = true ∧
        (i.immArgs.all fun k => c.args[k]?.all fun a =>
          a.val.intVal?.isSome && a.attrs.range.isNone && !a.attrs.rangeEmpty &&
            a.attrs.nofpclass.isNone) = true
    | .indirect _ => True := by
  have tail : (if c.fty.varargs = true then decide (c.fty.params.length ≤ c.args.length)
      else c.fty.params.length == c.args.length) = true →
      (c.args.take c.fty.params.length).map (·.ty) = c.fty.params → c.tailOk := fun h1 h2 =>
    ⟨by split at h1 <;> simp_all, h2⟩
  unfold Call.shapeOk at h
  cases hcal : c.callee with
  | defined f =>
    simp only [hcal] at h
    cases hf : m.funcs[f]? with
    | none => simp [hf, fail] at h
    | some fn =>
      simp only [hf, Check.bind_eq_ok, Check.req_eq_ok, beq_iff_eq] at h
      exact ⟨tail h.2.2.2.1 h.2.2.2.2.1, fn, hf, h.1⟩
  | external d =>
    simp only [hcal] at h
    cases hd : m.decls[d]? with
    | none => simp [hd, fail] at h
    | some dc =>
      simp only [hd, Check.bind_eq_ok, Check.req_eq_ok, beq_iff_eq] at h
      exact ⟨tail h.2.2.2.1 h.2.2.2.2.1, dc, hd, h.1⟩
  | indirect p =>
    simp only [hcal, Check.bind_eq_ok, Check.req_eq_ok, beq_iff_eq] at h
    exact ⟨tail h.2.1 h.2.2.1, trivial⟩
  | intrinsic i =>
    simp only [hcal, Check.bind_eq_ok, Check.req_eq_ok, beq_iff_eq] at h
    exact ⟨tail h.2.2.2.2.1 h.2.2.2.2.2.1, h.1, h.2.1⟩

theorem Func.wf_block {m : Module} {fn : Func} {l : Label} {b : Block} (h : Func.wf m fn = .ok ())
    (hb : fn.blocks[l]? = some b) : Block.wf m fn l b = .ok () := by
  simp only [Func.wf, Check.bind_eq_ok, Check.allOk_eq_ok] at h
  have := h.2.2.2.2 (b, l) (List.mem_zipIdx_iff_getElem?.mpr (by simpa using hb))
  simpa using this

/-- What the checker establishes for one block. -/
structure Block.Facts (m : Module) (fn : Func) (l : Label) (b : Block) : Prop where
  cert : Block.certOk fn l b = .ok ()
  insts : Inst.wfList m (fn.inCtx l ++ b.params.toArray) 0 b.insts = .ok ()
  term : Term.wf m fn l (fn.endCtx l) b.term = .ok ()

theorem Block.wf_facts {m : Module} {fn : Func} {l : Label} {b : Block}
    (h : Block.wf m fn l b = .ok ()) : Block.Facts m fn l b := by
  simp only [Block.wf, Check.bind_eq_ok, Check.at_eq_ok] at h
  exact ⟨h.1, h.2.2.2.1, h.2.2.2.2.2⟩

theorem Module.wf_block {m : Module} {f : FnId} {fn : Func} {l : Label} {b : Block}
    (hm : m.wf = .ok ()) (hf : m.funcs[f]? = some fn) (hb : fn.blocks[l]? = some b) :
    Block.Facts m fn l b :=
  Block.wf_facts (Func.wf_block (Module.wf_func hm hf) hb)

/-- The certificate of a block: `inherit` is the inherited context's size; the entry block has
no idom, no landing pad and the function's parameters; any other block an idom that precedes
it. -/
theorem Block.certOk_ok {fn : Func} {l : Label} {b : Block} (h : Block.certOk fn l b = .ok ()) :
    b.inherit = (fn.inCtx l).size ∧
      (l = 0 → b.idom = none ∧ b.landing = none ∧ b.params = fn.ty.params) ∧
      (l ≠ 0 → ∃ p, b.idom = some p ∧ p < l) := by
  simp only [Block.certOk, Check.bind_eq_ok, Check.req_eq_ok, beq_iff_eq] at h
  obtain ⟨hid, hinh⟩ := h
  refine ⟨hinh, fun hl => ?_, fun hl => ?_⟩
  · simp only [Block.idomOk, hl, ↓reduceIte, Check.bind_eq_ok, Check.req_eq_ok,
      Option.isNone_iff_eq_none, beq_iff_eq] at hid
    exact hid
  · simp only [Block.idomOk, hl, ↓reduceIte] at hid
    split at hid
    · rename_i p hp; exact ⟨p, hp, by simpa using hid⟩
    · simp at hid

theorem Edge.wf_ok {m : Module} {fn : Func} {src : Label} {e : Edge}
    (h : Edge.wf m fn src e = .ok ()) :
    ∃ t, fn.blocks[e.jump.target]? = some t ∧ e.jump.target ≠ 0 ∧
      t.params.length = e.extra.length + e.jump.args.length ∧
      t.params.take e.extra.length = e.extra ∧
      (∀ p ∈ e.jump.args.zip (t.params.drop e.extra.length), Opd.HasTy m e.ctx p.1 p.2) ∧
      ∃ p, t.idom = some p ∧ fn.dominates p src = true := by
  unfold Edge.wf at h
  split at h
  · simp at h
  · rename_i t ht
    simp only [Edge.targetOk, Check.bind_eq_ok, Check.req_eq_ok, bne_iff_ne, ne_eq, beq_iff_eq,
      Opd.checkAll_eq_ok] at h
    obtain ⟨h0, -, hlen, htake, hargs, hidom⟩ := h
    refine ⟨t, ht, h0, hlen, htake, hargs, ?_⟩
    unfold Block.idomDominates at hidom
    split at hidom
    · rename_i p hp; exact ⟨p, hp, by simpa using hidom⟩
    · simp at hidom

/-! ## Soundness theorems -/

section
variable {m : Module} {f : FnId} {fn : Func} {l : Label} {b : Block}

/-- The semantics reads `inherit`; the checker makes it the size of the inherited context. -/
theorem inherit_eq (hm : m.wf = .ok ()) (hf : m.funcs[f]? = some fn)
    (hb : fn.blocks[l]? = some b) : b.inherit = (fn.inCtx l).size :=
  (Block.certOk_ok (Module.wf_block hm hf hb).cert).1

/-- Every operand of instruction `j` is in scope with its declared type. -/
theorem inst_opds_typed (hm : m.wf = .ok ()) (hf : m.funcs[f]? = some fn)
    (hb : fn.blocks[l]? = some b) {j : Nat} {i : Inst} (hi : b.insts[j]? = some i) :
    ∀ p ∈ i.opdTys, Opd.HasTy m (b.ctx (fn.inCtx l) j) p.1 p.2 := by
  have h := Inst.wfList_ok (Module.wf_block hm hf hb).insts hi
  simp only [Inst.wf, Check.bind_eq_ok, Opd.checkAll_eq_ok] at h
  have e : fn.inCtx l ++ b.params.toArray ++ ((b.insts.take j).map Inst.resultTy).toArray =
      b.ctx (fn.inCtx l) j := by
    rw [Block.ctx, Array.append_assoc]; simp
  rw [e] at h; exact h.1

/-- Instruction `j` passes its instruction-specific rules (flags, shapes, call signatures). -/
theorem inst_shape_ok (hm : m.wf = .ok ()) (hf : m.funcs[f]? = some fn)
    (hb : fn.blocks[l]? = some b) {j : Nat} {i : Inst} (hi : b.insts[j]? = some i) :
    i.shapeOk m = .ok () := by
  have h := Inst.wfList_ok (Module.wf_block hm hf hb).insts hi
  simp only [Inst.wf, Check.bind_eq_ok] at h; exact h.2

/-- The terminator passes its terminator-specific rules (`ret` matches the return type, `invoke`'s
call is well formed, …). -/
theorem term_shape_ok (hm : m.wf = .ok ()) (hf : m.funcs[f]? = some fn)
    (hb : fn.blocks[l]? = some b) : b.term.shapeOk m fn = .ok () := by
  have h := (Module.wf_block hm hf hb).term
  simp only [Term.wf, Check.bind_eq_ok] at h; exact h.2.1

/-- Every operand the terminator reads is in scope with its declared type. -/
theorem term_opds_typed (hm : m.wf = .ok ()) (hf : m.funcs[f]? = some fn)
    (hb : fn.blocks[l]? = some b) :
    ∀ p ∈ b.term.opdTys fn.ty.ret, Opd.HasTy m (fn.endCtx l) p.1 p.2 := by
  have h := (Module.wf_block hm hf hb).term
  simp only [Term.wf, Check.bind_eq_ok, Opd.checkAll_eq_ok] at h; exact h.1

/-- Under a typed environment, the operands of instruction `j` evaluate to values of their
declared types. -/
theorem inst_eval_typed (hm : m.wf = .ok ()) (hf : m.funcs[f]? = some fn)
    (hb : fn.blocks[l]? = some b) {j : Nat} {i : Inst} (hi : b.insts[j]? = some i) {ρ : Env}
    {ev : Opd → Option Val} (hρ : Env.Typed (b.ctx (fn.inCtx l) j) ρ) (hev : OpdEval m ρ ev) :
    ∃ vs, i.opdTys.mapM (fun p => ev p.1) = some vs ∧
      Val.haveTys vs (i.opdTys.map (·.2)) = true :=
  Opd.evalPairs hρ hev (inst_opds_typed hm hf hb hi)

/-- The same for the terminator's operands. -/
theorem term_eval_typed (hm : m.wf = .ok ()) (hf : m.funcs[f]? = some fn)
    (hb : fn.blocks[l]? = some b) {ρ : Env} {ev : Opd → Option Val}
    (hρ : Env.Typed (fn.endCtx l) ρ) (hev : OpdEval m ρ ev) :
    ∃ vs, (b.term.opdTys fn.ty.ret).mapM (fun p => ev p.1) = some vs ∧
      Val.haveTys vs ((b.term.opdTys fn.ty.ret).map (·.2)) = true :=
  Opd.evalPairs hρ hev (term_opds_typed hm hf hb)

/-- **Jumps are well typed.** For an edge of block `l`'s terminator, the target exists, and the
environment the jump builds from a typed source scope, the pushed values (`extra`: the
landing-pad payload) and values of the target's remaining parameter types has the target's
context. -/
theorem jump_typed (hm : m.wf = .ok ()) (hf : m.funcs[f]? = some fn)
    (hb : fn.blocks[l]? = some b) {e : Edge} (he : e ∈ b.term.edges (fn.endCtx l)) :
    ∃ t, fn.blocks[e.jump.target]? = some t ∧ e.jump.target ≠ 0 ∧
      e.jump.args.length = (t.params.drop e.extra.length).length ∧
      (∀ p ∈ e.jump.args.zip (t.params.drop e.extra.length), Opd.HasTy m e.ctx p.1 p.2) ∧
      ∀ (ρ : Env) (xs vs : List Val), Env.Typed e.ctx ρ → Val.haveTys xs e.extra = true →
        Val.haveTys vs (t.params.drop e.extra.length) = true →
        Env.Typed (t.ctx (fn.inCtx e.jump.target) 0) (Env.jump ρ t.inherit (xs ++ vs)) := by
  have hterm := (Module.wf_block hm hf hb).term
  simp only [Term.wf, Check.bind_eq_ok, Check.allOk_eq_ok] at hterm
  obtain ⟨t, ht, h0, hlen, htake, hargs, p, hp, hdom⟩ := Edge.wf_ok (hterm.2.2 e he)
  refine ⟨t, ht, h0, by simp; omega, hargs, fun ρ xs vs hρ hxs hvs => ?_⟩
  -- The target inherits its idom's end context, a prefix of the edge's scope.
  obtain ⟨hinh, -, hcert⟩ := Block.certOk_ok (Module.wf_block hm hf ht).cert
  obtain ⟨p', hp', hpl⟩ := hcert h0
  rw [hp] at hp'; cases hp'
  have hin : fn.inCtx e.jump.target = fn.endCtx p := by
    simp [Func.inCtx, Func.idomOf, ht, hp, hpl]
  obtain ⟨δ, hδ⟩ := Func.endCtx_prefix l hdom
  obtain ⟨δ', hδ'⟩ := Term.edges_ctx he
  rw [hδ', hδ, Array.append_assoc] at hρ
  have htk := hρ.take (fn.endCtx p).size
  rw [show (fn.endCtx p ++ (δ ++ δ')).take (fn.endCtx p).size = fn.endCtx p by simp] at htk
  have hps : Env.Typed t.params.toArray (xs ++ vs).toArray := by
    apply Env.Typed.ofHasTys
    rw [← List.take_append_drop e.extra.length t.params, htake]
    exact Val.haveTys_append hxs hvs
  have := (hρ.take (fn.endCtx p).size).append hps
  rw [Block.ctx_zero, hin, hinh, hin]
  rwa [show (fn.endCtx p ++ (δ ++ δ')).take (fn.endCtx p).size = fn.endCtx p by simp] at this

/-- The target of an unwinding edge is a landing pad. -/
theorem unwind_landing (hm : m.wf = .ok ()) (hf : m.funcs[f]? = some fn)
    (hb : fn.blocks[l]? = some b) {e : Edge} (he : e ∈ b.term.edges (fn.endCtx l))
    (hu : e.unwind = true) :
    ∃ t lp, fn.blocks[e.jump.target]? = some t ∧ t.landing = some lp := by
  have hterm := (Module.wf_block hm hf hb).term
  simp only [Term.wf, Check.bind_eq_ok, Check.allOk_eq_ok] at hterm
  have h := hterm.2.2 e he
  unfold Edge.wf at h
  split at h
  · simp at h
  · rename_i t ht
    simp only [Edge.targetOk, Check.bind_eq_ok, Check.req_eq_ok, beq_iff_eq, hu] at h
    obtain ⟨-, hl, -⟩ := h
    cases hlp : t.landing with
    | none => rw [hlp] at hl; simp at hl
    | some lp => exact ⟨t, lp, ht, hlp⟩

/-- The target of a well-typed jump inherits at most the source block's end scope (its idom's end
context is a prefix of it), so the jump environment keeps only levels of the source scope. -/
theorem jump_inherit_le (hm : m.wf = .ok ()) (hf : m.funcs[f]? = some fn)
    (hb : fn.blocks[l]? = some b) {e : Edge} (he : e ∈ b.term.edges (fn.endCtx l)) :
    ∃ t, fn.blocks[e.jump.target]? = some t ∧ t.inherit ≤ (fn.endCtx l).size := by
  have hterm := (Module.wf_block hm hf hb).term
  simp only [Term.wf, Check.bind_eq_ok, Check.allOk_eq_ok] at hterm
  obtain ⟨t, ht, h0, -, -, -, p, hp, hdom⟩ := Edge.wf_ok (hterm.2.2 e he)
  obtain ⟨hinh, -, hcert⟩ := Block.certOk_ok (Module.wf_block hm hf ht).cert
  obtain ⟨p', hp', hpl⟩ := hcert h0
  rw [hp] at hp'; cases hp'
  have hin : fn.inCtx e.jump.target = fn.endCtx p := by
    simp [Func.inCtx, Func.idomOf, ht, hp, hpl]
  obtain ⟨δ, hδ⟩ := Func.endCtx_prefix l hdom
  refine ⟨t, ht, ?_⟩
  rw [hinh, hin, hδ, Array.size_append]; omega

/-- **The jump environment of a well-typed jump has the target's context**, with the jump's
arguments evaluated by any sound operand evaluator in the source scope. -/
theorem jump_eval_typed (hm : m.wf = .ok ()) (hf : m.funcs[f]? = some fn)
    (hb : fn.blocks[l]? = some b) {e : Edge} (he : e ∈ b.term.edges (fn.endCtx l)) :
    ∃ t, fn.blocks[e.jump.target]? = some t ∧
      ∀ (ρ : Env) (ev : Opd → Option Val) (xs : List Val), Env.Typed e.ctx ρ → OpdEval m ρ ev →
        Val.haveTys xs e.extra = true →
        ∃ vs, e.jump.args.mapM ev = some vs ∧
          Env.Typed (t.ctx (fn.inCtx e.jump.target) 0) (Env.jump ρ t.inherit (xs ++ vs)) := by
  obtain ⟨t, ht, -, hlen, hargs, hjump⟩ := jump_typed hm hf hb he
  refine ⟨t, ht, fun ρ ev xs hρ hev hxs => ?_⟩
  obtain ⟨vs, hvs, hvt⟩ := Opd.evalZip hρ hev hlen hargs
  exact ⟨vs, hvs, hjump ρ xs vs hρ hxs hvt⟩

/-- The entry block: no inherited context, the function's parameters. Arguments of the
function's parameter types give a typed entry environment. -/
theorem entry_typed (hm : m.wf = .ok ()) (hf : m.funcs[f]? = some fn) :
    ∃ b, fn.blocks[0]? = some b ∧ b.inherit = 0 ∧ b.landing = none ∧
      ∀ args : List Val, Val.haveTys args fn.ty.params = true →
        Env.Typed (b.ctx (fn.inCtx 0) 0) args.toArray := by
  have h := Module.wf_func hm hf
  simp only [Func.wf, Check.bind_eq_ok, Check.req_eq_ok, decide_eq_true_eq] at h
  obtain ⟨b, hb⟩ : ∃ b, fn.blocks[0]? = some b :=
    ⟨fn.blocks[0], Array.getElem?_eq_getElem h.2.2.2.1⟩
  obtain ⟨hinh, h0, -⟩ := Block.certOk_ok (Module.wf_block hm hf hb).cert
  obtain ⟨hidom, hland, hparams⟩ := h0 rfl
  have hin : fn.inCtx 0 = #[] := by simp [Func.inCtx, Func.idomOf, hb, hidom]
  refine ⟨b, hb, by rw [hinh, hin]; rfl, hland, fun args hargs => ?_⟩
  rw [Block.ctx_zero, hin, hparams, Array.empty_append]
  exact Env.Typed.ofHasTys hargs

end

/-! ## Address spaces (docs: modules and global values, "Address spaces of a target") -/

theorem Module.wf_spacesOk {m : Module} (hm : m.wf = .ok ()) : m.spacesOk = .ok () := by
  simp only [Module.wf, Check.bind_eq_ok] at hm
  exact hm.2.2.2.1

/-- What the checker establishes about address spaces (`Module.spacesOk`). -/
structure Module.SpaceFacts (m : Module) : Prop where
  spaces : ∀ s ∈ m.spaces, m.target.supports s = true
  casts : ∀ c ∈ m.casts, c.1 ≠ c.2 ∧ m.target.supports c.1 = true ∧ m.target.supports c.2 = true
  accesses : ∀ sp ∈ m.accesses, m.target.supports sp.via = true ∧ sp.rangesOk = true
  globals : ∀ g ∈ m.globals.toList, Global.spaceOk m.target g = .ok ()

theorem Module.spacesOk_facts {m : Module} (h : m.spacesOk = .ok ()) : m.SpaceFacts := by
  simp only [Module.spacesOk, Check.bind_eq_ok, Check.allOk_eq_ok, Check.req_eq_ok,
    Check.at_eq_ok, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨hs, hc, ha, hg⟩ := h
  exact ⟨hs, fun c hc' => ⟨(hc c hc').1.1, (hc c hc').1.2, (hc c hc').2⟩, ha, hg⟩

/-- **Every address space a well-formed module writes is its target's.** -/
theorem Module.spaces_supported {m : Module} (hm : m.wf = .ok ()) :
    ∀ s ∈ m.spaces, m.target.supports s = true :=
  (Module.spacesOk_facts (Module.wf_spacesOk hm)).spaces

/-- An instruction's spaces are its module's. -/
theorem Module.inst_spaces {m : Module} {i : Inst} (hi : i ∈ m.insts) {s : AddrSpace}
    (hs : s ∈ i.spaces) : s ∈ m.spaces := by
  obtain ⟨fn, hfn, hb⟩ := List.mem_flatMap.mp hi
  obtain ⟨b, hb, hib⟩ := List.mem_flatMap.mp hb
  exact List.mem_append_right _ <| List.mem_flatMap.mpr ⟨fn, hfn, List.mem_append_right _ <|
    List.mem_flatMap.mpr ⟨b, hb, List.mem_append_left _ <| List.mem_append_right _ <|
      List.mem_flatMap.mpr ⟨i, hib, hs⟩⟩⟩

/-- An instruction's `addrspacecast`s are its module's. -/
theorem Module.inst_casts {m : Module} {i : Inst} (hi : i ∈ m.insts) {c : AddrSpace × AddrSpace}
    (hc : c ∈ i.casts) : c ∈ m.casts := by
  obtain ⟨fn, hfn, hb⟩ := List.mem_flatMap.mp hi
  obtain ⟨b, hb, hib⟩ := List.mem_flatMap.mp hb
  exact List.mem_append_right _ <| List.mem_flatMap.mpr ⟨fn, hfn, List.mem_append_right _ <|
    List.mem_flatMap.mpr ⟨b, hb, List.mem_append_left _ <| List.mem_flatMap.mpr ⟨i, hib, hc⟩⟩⟩

/-- **A global of a read-only space is constant** in a well-formed module, so its block is
read-only and a store into it is UB (`Mem.allocGlobal`, `Mem.storeVia_readOnly`). -/
theorem Module.readOnly_isConst {m : Module} (hm : m.wf = .ok ()) {g : Global}
    (hg : g ∈ m.globals.toList) (hro : m.target.readOnly g.space = true) : g.isConst = true := by
  have h := (Module.spacesOk_facts (Module.wf_spacesOk hm)).globals g hg
  simp only [Global.spaceOk, Check.bind_eq_ok, Check.req_eq_ok, Bool.or_eq_true,
    Bool.not_eq_true'] at h
  rcases h.1 with h | h
  · rw [hro] at h; cases h
  · exact h

/-! ### The x86-64 collapse -/

/-- **A well-formed x86-64 module writes address space 0 only**: x86-64 supports no other
(`Target.x86_supports`). -/
theorem Module.x86_spaces {m : Module} (hm : m.wf = .ok ()) (hT : m.target = .x86) :
    ∀ s ∈ m.spaces, s = 0 := by
  intro s hs
  have h := Module.spaces_supported hm s hs
  rwa [hT, Target.x86_supports, beq_iff_eq] at h

/-- **Every access of a well-formed x86-64 module goes through space 0**, and so does every
`getelementptr`: the space of each access (`Inst.accSpace?`), which is the hypothesis
of `Mem.x86_loadVia` and `Mem.x86_storeVia`, and the space of each `getelementptr`'s base. -/
theorem Module.x86_access {m : Module} (hm : m.wf = .ok ()) (hT : m.target = .x86) {i : Inst}
    (hi : i ∈ m.insts) :
    (∀ sp, i.accSpace? = some sp → sp.via = 0) ∧
      ∀ fl t base idxs as, i = .gep fl t base idxs as → as = 0 := by
  refine ⟨fun sp hsp => ?_, fun fl t base idxs as hg => ?_⟩
  · have h := ((Module.spacesOk_facts (Module.wf_spacesOk hm)).accesses sp
      (List.mem_filterMap.mpr ⟨i, hi, hsp⟩)).1
    rwa [hT, Target.x86_supports, beq_iff_eq] at h
  · subst hg
    exact Module.x86_spaces hm hT _ (Module.inst_spaces hi (by
      simp [Inst.spaces, Inst.opdTys, Opd.tySpaces, Ty.spaces]))

/-- **A well-formed x86-64 module has no `addrspacecast`**, as an instruction or inside a
constant (`Module.casts`): a cast converts between two different spaces of the target
(`LangRef c46feed:13742-13744`), and x86-64 has one. -/
theorem Module.x86_cast {m : Module} (hm : m.wf = .ok ()) (hT : m.target = .x86) :
    m.casts = [] := by
  have hc := (Module.spacesOk_facts (Module.wf_spacesOk hm)).casts
  rw [hT] at hc
  cases h : m.casts with
  | nil => rfl
  | cons c _ =>
    obtain ⟨hne, ha, hb⟩ := hc c (by rw [h]; exact List.mem_cons_self ..)
    simp only [Target.x86_supports, beq_iff_eq] at ha hb
    exact absurd (ha.trans hb.symm) hne

/-- In particular no instruction of a well-formed x86-64 module is an `addrspacecast`. -/
theorem Module.x86_noCastInst {m : Module} (hm : m.wf = .ok ()) (hT : m.target = .x86) {i : Inst}
    (hi : i ∈ m.insts) (fl : CastFlags) (src dst : Ty) (a : Opd) :
    i ≠ .cast .addrspacecast fl src dst a := by
  rintro rfl
  have := Module.inst_casts hi (c := (src.ptrSpace, dst.ptrSpace)) (by simp [Inst.casts])
  rw [Module.x86_cast hm hT] at this
  cases this

/-! ## GPU constructs (docs: threads and GPU launches, "GPU kernels in the front end") -/

theorem Module.wf_gpuOk {m : Module} (hm : m.wf = .ok ()) : m.gpuOk = .ok () := by
  simp only [Module.wf, Check.bind_eq_ok] at hm
  exact hm.2.2.2.2

/-- What the checker establishes about the GPU constructs (`Module.gpuOk`). -/
structure Module.GpuFacts (m : Module) : Prop where
  /-- The kernels are the definitions of calling convention `ptx_kernel`, in order. -/
  kernels : m.kernels.map (·.fn) =
    (m.funcs.toList.zipIdx.filter (·.1.cc == some ptxKernelCC)).map (·.2)
  /-- Each kernel entry is well formed. -/
  kernelOk : ∀ k ∈ m.kernels, k.ok m = true
  /-- Each global's kind fits it. -/
  kindOk : ∀ g ∈ m.globals.toList, g.kindOk = true
  /-- Each call's convergence is allowed. -/
  convergentOk : ∀ c ∈ m.calls, c.convergentOk = true
  /-- No call is to a kernel. -/
  noKernelCall : ∀ c ∈ m.calls, ∀ f, c.callee = .defined f → m.kernel? f = none
  /-- No declaration is `convergent`. -/
  declsNotConvergent : ∀ d ∈ m.decls.toList, d.attrs.convergent = false
  /-- A module with a GPU construct is of the `nvptx64` target. -/
  target : (!m.kernels.isEmpty || m.globals.any (·.kind != .plain) || m.calls.any Call.isGpu ||
    m.funcs.any (·.attrs.convergent)) = true → m.target = .nvptx

theorem Module.gpuOk_facts {m : Module} (h : m.gpuOk = .ok ()) : m.GpuFacts := by
  simp only [Module.gpuOk, Check.bind_eq_ok, Check.allOk_eq_ok, Check.req_eq_ok, beq_iff_eq,
    Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨hk, hko, hg, hc, hkc, hd, ht⟩ := h
  refine ⟨hk, hko, hg, hc, fun c hc' f hf => ?_, fun d hd' => ?_, fun hgpu => ?_⟩
  · have := hkc c hc'
    rw [hf] at this
    simpa using this
  · have := Array.all_eq_true.mp hd
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd'
    simpa using this i (by simpa using hi)
  · rcases ht with ht | ht
    · rw [ht] at hgpu; cases hgpu
    · exact ht

/-- **A well-formed x86-64 module has no GPU construct**: no kernel, every global `plain`, no
call of a GPU intrinsic and no `convergent` attribute on a call, a definition or a declaration.
Such a module is one of the fragment without the GPU mode, which the semantics runs as before:
the GPU mode is a conservative extension of the syntax on x86-64. -/
theorem Module.x86_noGpu {m : Module} (hm : m.wf = .ok ()) (hT : m.target = .x86) :
    m.kernels = [] ∧ (∀ g ∈ m.globals.toList, g.kind = .plain) ∧
      (∀ c ∈ m.calls, c.attrs.convergent = false ∧ ∀ g, c.callee ≠ .intrinsic (.gpu g)) ∧
      (∀ fn ∈ m.funcs.toList, fn.attrs.convergent = false) ∧
      ∀ d ∈ m.decls.toList, d.attrs.convergent = false := by
  have h := Module.gpuOk_facts (Module.wf_gpuOk hm)
  have hng : (!m.kernels.isEmpty || m.globals.any (·.kind != .plain) ||
      m.calls.any Call.isGpu || m.funcs.any (·.attrs.convergent)) = false := by
    cases hb : (!m.kernels.isEmpty || m.globals.any (·.kind != .plain) ||
      m.calls.any Call.isGpu || m.funcs.any (·.attrs.convergent))
    · rfl
    · have := h.target hb; rw [hT] at this; cases this
  simp only [Bool.or_eq_false_iff, Bool.not_eq_false', List.isEmpty_iff, Array.any_eq_false,
    List.any_eq_false, bne_eq_false_iff_eq, Bool.not_eq_true] at hng
  obtain ⟨⟨⟨hk, hg⟩, hc⟩, hf⟩ := hng
  refine ⟨hk, fun g hg' => ?_, fun c hc' => ?_, fun fn hf' => ?_, h.declsNotConvergent⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg'
    simpa using hg i (by simpa using hi)
  · have := hc c hc'
    simp only [Call.isGpu, Bool.or_eq_false_iff] at this
    refine ⟨this.1, fun g he => ?_⟩
    have := this.2
    rw [he] at this
    simp at this
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf'
    simpa using hf i (by simpa using hi)

end LLVM2Lean.IR
