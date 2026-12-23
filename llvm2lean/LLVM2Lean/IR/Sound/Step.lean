import LLVM2Lean.IR.Sound.BeginCall

/-!
# The frame step of a defined function (docs: semantics, "The machine"; semantics, "The LLVM frame")

`fnStep` keeps the frame invariant (`FrameSteps.fnStep`), given the per-instruction lemma
(`InstOk`) and the C++ runtime's checks on unwinding payloads (`EhOk`).
-/

namespace LLVM2Lean.IR.Sound

open LLVM2Lean FVM LLVM2Lean.IR

variable {m : Module} {n : Nat} {cfg : SemCfg}

section
variable [Who]

/-- **The plain instructions** (`Inst.exec` of an instruction that is neither a call nor an
`alloca`, under any mask `ur` of its effect check and any floating-point configuration `fp`):
with operands of their declared types in a typed environment, and passing the checker's
instruction rules, they raise no `illFormed`, return a value of the instruction's result type, and
keep the invariant. -/
def InstOk (m : Module) : Prop :=
  ∀ (Γ : Ctx) (ρ : Env) (i : Inst) (n : Nat) (ur : List Nat) (fp : FpCfg) (sl : I2PSlice)
    (tgt : Target),
    (∀ c, i ≠ .call c) → (∀ t cw o a d, i ≠ .alloca t cw o a d) →
    (∀ p ∈ i.opdTys, Opd.HasTy m Γ p.1 p.2) →
    i.shapeOk m = .ok () → i.gepSigned = true → Env.Typed Γ ρ →
    ST (Inv m n) (i.exec ρ ur fp sl tgt) (fun v s => v.hasTy i.resultTy = true ∧ Inv m n s)

/-- **The C++ runtime's checks of an unwinding payload** (`Eh.checkResume`, `Eh.landing?`): on a
`{ ptr, i32 }` payload they raise no `illFormed`, keep the invariant, and a landing pad receives a
`{ ptr, i32 }` payload. -/
def EhOk (m : Module) : Prop :=
  (∀ (e : Val) (n : Nat), e.hasTy Ty.lpad = true →
    ST (Inv m n) (Eh.checkResume e) (fun _ s => Inv m n s)) ∧
  (∀ (lp : LandingPad) (e : Val) (n : Nat), e.hasTy Ty.lpad = true →
    ST (Inv m n) (Eh.landing? m lp e) (fun r s => (∀ e', r = some e' → e'.hasTy Ty.lpad = true) ∧
      Inv m n s))

end

/-! ## Small steps -/

section
variable {w : Who}

/-- The `nosync` check of an atomic access keeps the invariant. -/
theorem ST.syncCheck {P : St → Prop} (a : Atomic) : ST P (IR.syncCheck a) (fun _ s => P s) := by
  unfold IR.syncCheck
  exact ST.pure _ fun _ h => h

/-- The module's `nosync` check at the end of an instruction's step keeps the invariant: it cuts
the run (the callback cut, `StG.extSyncCut?`), notes a deferred reason (`StG.deferNote`, which the
invariant does not read) or throws. -/
theorem ST.nosyncLate {m' : Module} {n : Nat} (i : Inst) :
    ST (Inv m n) (IR.nosyncLate m' i) (fun _ s => Inv m n s) := by
  unfold IR.nosyncLate
  split
  · exact ST.pure _ fun _ h => h
  · split
    · refine ST.get.bind fun s₁ => ?_
      split
      · split
        · refine ST.get.bind fun s₂ => ?_
          split
          · exact ST.throw_bind (e := .cut _) trivial
          · exact ST.modify fun s h =>
              ⟨⟨h.2.2.1.globals, h.2.2.1.funcs, h.2.2.1.decls, h.2.2.1.blocks, h.2.2.1.active,
                h.2.2.1.handlers⟩, h.2.2.2⟩
        · refine ST.get.bind fun s₂ => ?_
          split
          · exact ST.throw_bind (e := .cut _) trivial
          · exact ST.unsupported _
      · exact ST.pure _ fun _ h => h.2
    · exact ST.pure _ fun _ h => h

theorem ST.checkInstEffect (hC : ConstOk m) {Γ : Ctx} {ρ : Env} (hρ : Env.Typed Γ ρ) {i : Inst}
    (hopds : ∀ p ∈ i.opdTys, Opd.HasTy m Γ p.1 p.2) (hgs : ∀ p ∈ i.opdTys, p.1.gepSigned = true) :
    ST (Inv m n) (IR.checkInstEffect ρ i) (fun _ s => Inv m n s) := by
  -- The check of an access through `p`: nothing under `StG.accessFree`, else the pointer's
  -- `checkRead`, `checkWrite`, `checkAtomicWrite`, `checkRmw` or `checkAtomicRmw` (`f`).
  have hp : ∀ (p : Opd) (t : Ty) (as : AddrSpace) (al : Nat), (p, Ty.ptr as) ∈ i.opdTys →
      ∀ (f : PPtr → Nat → M (List Nat × Option InitPz)),
      (∀ q, ST (Inv m n) (f q t.storeSize) (fun _ s => Inv m n s)) → ∀ s₁ : St,
      ST (fun s => s₁ = s ∧ Inv m n s)
        (if s₁.accessFree = true then (Pure.pure ([], none) : M (List Nat × Option InitPz)) else
          (p.eval ρ >>= fun v => v.asPtr >>= fun q => q.resolveR t.storeSize al >>= fun r =>
            f r.1 t.storeSize))
        (fun _ s => Inv m n s) :=
    fun p t as al h f hf s₁ => by
      split
      · exact ST.pure _ fun _ h => h.2
      · refine ((ST.opdEval hC hρ (hopds _ h) (hgs _ h)).pre fun _ h => h.2).bind fun v => ?_
        refine ST.pure_pre fun hv => ?_
        obtain ⟨q, rfl⟩ := Typing.ptr_iff.mp hv
        rw [Val.asPtr_ptr, pure_bind]
        exact (ST.resolveR q _ _ _).bind fun r => hf r.1
  -- A volatile access's check: nothing outside the module's memory (`StG.volatileReaches`).
  have hr : ∀ (chk : PPtr → Nat → M (List Nat × Option InitPz)) (k : Nat),
      (∀ q, ST (Inv m n) (chk q k) (fun _ s => Inv m n s)) → ∀ q,
      ST (Inv m n) (MonadState.get >>= fun s => if s.volatileReaches q k = true then chk q k
        else Pure.pure ([], none) : M (List Nat × Option InitPz)) (fun _ s => Inv m n s) :=
    fun chk k hc q => ST.get.bind fun s₁ => by
      split
      · exact (hc q).pre fun _ h => h.2
      · exact ST.pure _ fun _ h => h.2
  have hv : ∀ (vol : Bool) (chk : PPtr → Nat → M (List Nat × Option InitPz)) (k : Nat),
      (∀ q, ST (Inv m n) (chk q k) (fun _ s => Inv m n s)) → ∀ q,
      ST (Inv m n) (if vol = true then (MonadState.get >>= fun s =>
          if s.volatileReaches q k = true then chk q k else Pure.pure ([], none)) else chk q k :
          M (List Nat × Option InitPz))
        (fun _ s => Inv m n s) :=
    fun vol chk k hc q => by
      split
      · exact hr chk k hc q
      · exact hc q
  cases i
  case load t p al vol _ ao sp =>
    have := hp p t sp.via (alignOr t al) (by simp [Inst.opdTys])
      (fun q k => if vol = true then (MonadState.get >>= fun s =>
        if s.volatileReaches q k = true then IR.checkRead q k else Pure.pure ([], none))
        else IR.checkRead q k) (hv vol IR.checkRead _ fun q => ST.checkRead q _)
    cases ao with
    | none => exact ST.get.bind fun s₁ => this s₁
    | some a => exact (ST.syncCheck a).bind fun _ => ST.get.bind fun s₁ => this s₁
  case store t v p _ vol ao sp =>
    -- A volatile store's check is an atomic one's (`checkAtomicWrite`), as a plain atomic store's.
    cases ao with
    | none =>
      cases vol
      · exact ST.get.bind fun s₁ =>
          hp p t sp.via _ (by simp [Inst.opdTys]) IR.checkWrite (fun q => ST.checkWrite q _) s₁
      · exact ST.get.bind fun s₁ =>
          hp p t sp.via _ (by simp [Inst.opdTys])
            (fun q k => MonadState.get >>= fun s =>
              if s.volatileReaches q k = true then IR.checkAtomicWrite q k else Pure.pure ([], none))
            (hr IR.checkAtomicWrite _ fun q => ST.checkAtomicWrite q _) s₁
    | some a =>
      cases vol with
      | false =>
        exact (ST.syncCheck a).bind fun _ => ST.get.bind fun s₁ =>
          hp p t sp.via _ (by simp [Inst.opdTys])
            (fun q k => if Bool.false = true then (MonadState.get >>= fun s =>
              if s.volatileReaches q k = true then IR.checkAtomicWrite q k else Pure.pure ([], none))
              else IR.checkAtomicWrite q k)
            (hv Bool.false IR.checkAtomicWrite _ fun q => ST.checkAtomicWrite q _) s₁
      | true =>
        exact (ST.syncCheck a).bind fun _ => ST.get.bind fun s₁ =>
          hp p t sp.via _ (by simp [Inst.opdTys])
            (fun q k => if Bool.true = true then (MonadState.get >>= fun s =>
              if s.volatileReaches q k = true then IR.checkAtomicWrite q k else Pure.pure ([], none))
              else IR.checkAtomicWrite q k)
            (hv Bool.true IR.checkAtomicWrite _ fun q => ST.checkAtomicWrite q _) s₁
  case cmpxchg t p _ _ _ _ vol _ _ _ _ =>
    exact (ST.syncCheck _).bind fun _ => ST.get.bind fun s₁ =>
      hp p t 0 _ (by simp [Inst.opdTys])
        (fun q k => if vol = true then (MonadState.get >>= fun s =>
          if s.volatileReaches q k = true then IR.checkRmw q k else Pure.pure ([], none))
          else IR.checkRmw q k) (hv vol IR.checkRmw _ fun q => ST.checkRmw q _) s₁
  case atomicrmw _ t p _ _ vol _ _ =>
    exact (ST.syncCheck _).bind fun _ => ST.get.bind fun s₁ =>
      hp p t 0 _ (by simp [Inst.opdTys])
        (fun q k => if vol = true then (MonadState.get >>= fun s =>
          if s.volatileReaches q k = true then IR.checkAtomicRmw q k else Pure.pure ([], none))
          else IR.checkAtomicRmw q k) (hv vol IR.checkAtomicRmw _ fun q => ST.checkAtomicRmw q _) s₁
  case fence a => exact (ST.syncCheck a).bind fun _ => ST.pure _ fun _ h => h
  all_goals exact ST.pure _ fun _ h => h

/-- **A `cmpxchg`'s write check after it** (`checkCasWrite`) keeps the invariant: when it succeeded,
the effect check of a write through its pointer operand, as `ST.checkInstEffect`'s; nothing
otherwise, and for any other instruction. -/
theorem ST.checkCasWrite (hC : ConstOk m) {Γ : Ctx} {ρ : Env} (hρ : Env.Typed Γ ρ) {i : Inst}
    (hopds : ∀ p ∈ i.opdTys, Opd.HasTy m Γ p.1 p.2) (hgs : ∀ p ∈ i.opdTys, p.1.gepSigned = true)
    (v : Val) : ST (Inv m n) (IR.checkCasWrite ρ i v) (fun _ s => Inv m n s) := by
  cases i
  case cmpxchg t p c nw al w vol so fo sc sp =>
    have hm : (p, Ty.ptr 0) ∈ (Inst.cmpxchg t p c nw al w vol so fo sc sp).opdTys := by
      simp [Inst.opdTys]
    simp only [IR.checkCasWrite]
    split
    · refine ST.get.bind fun s₁ => ?_
      split
      · exact ST.pure _ fun _ h => h.2
      · refine ((ST.opdEval hC hρ (hopds _ hm) (hgs _ hm)).pre fun _ h => h.2).bind fun u => ?_
        refine ST.pure_pre fun hu => ?_
        obtain ⟨q, rfl⟩ := Typing.ptr_iff.mp hu
        rw [Val.asPtr_ptr, pure_bind]
        refine (ST.resolveR q _ _ _).bind fun r => ?_
        split
        · refine ST.get.bind fun s₂ => ?_
          split
          · exact ((ST.checkWrite _ _).pre fun _ h => h.2).bind fun _ => ST.pure _ fun _ h => h
          · exact ST.pure _ fun _ h => h.2
        · exact (ST.checkWrite _ _).bind fun _ => ST.pure _ fun _ h => h
    · exact ST.pure _ fun _ h => h
  all_goals exact ST.pure _ fun _ h => h

theorem ST.getDefined {P : St → Prop} {w : Nat} (why : String) (x : PVal w) :
    ST P (PVal.getDefined why x : M (BitVec w)) (fun _ s => P s) := by
  cases x with
  | val x => exact ST.pure _ fun _ h => h
  | poison => exact ST.throwThe trivial

theorem ST.asCond {P : St → Prop} {w : Nat} (why : String) {v : Val} (hv : v.hasTy (.int w) = true) :
    ST P (Val.asCond w why v : M (BitVec w)) (fun _ s => P s) := by
  obtain ⟨x, rfl⟩ := Typing.int_iff.mp hv
  unfold Val.asCond
  rw [Val.asInt_int, pure_bind]
  exact ST.getDefined why x

/-- `alloca` inside a function (a frame exists) returns a pointer. -/
theorem ST.allocaStep (hC : ConstOk m) {Γ : Ctx} {ρ : Env} (hρ : Env.Typed Γ ρ) (st sd : Bool)
    (t : Ty) (cw : Nat) {count : Opd} (hcount : Opd.HasTy m Γ count (.int cw))
    (hg : count.gepSigned = true) (align : Nat) :
    ST (Inv m (n + 1)) (IR.allocaStep cfg ρ st sd t cw count align)
      (fun v s => v.hasTy .ptr = true ∧ Inv m (n + 1) s) := by
  unfold IR.allocaStep
  simp only [stackWrite_charge]
  refine (ST.opdEval hC hρ hcount hg).bind fun v => ?_
  refine ST.pure_pre fun hv => ?_
  obtain ⟨x, rfl⟩ := Typing.int_iff.mp hv
  rw [Val.asInt_int, pure_bind]
  refine (ST.getDefined _ x).bind fun k => ?_
  try dsimp only
  split
  · exact ST.ub_bind _
  refine ST.chooseInt.bind fun c => ?_
  refine ((ST.memWrite_inv (k := n + 1) (fun _ _ => Mem.charge_noIll _ _)
    fun s mm hs h => by rw [Mem.charge_frames h, hs.frames]).pre
      fun s ⟨s₀, hs₀, hs⟩ => hs ▸ hs₀.bump _).bind fun _ => ?_
  refine (ST.liftMem_inv (R := fun _ => True) (k := n + 1) (fun s hs => Mem.alloca_noIll ?_ _ _ _ _)
    fun s p mm hs h => ⟨trivial, by rw [Mem.alloca_frames h, hs.frames]⟩).bind fun p => ?_
  · intro h0; have := hs.frames; rw [h0] at this; cases this
  · exact ST.pure _ fun _ h => ⟨rfl, h.2⟩

/-- The callee's return attributes of a call target (`CallTarget.retAttrs`) are read from code of
the module, and fit the callee's return type. -/
theorem ST.retAttrs (hm : m.wf = .ok ()) {tgt : CallTarget} {fty : FnTy}
    (hcode : tgt.code.ty? m = some fty) :
    ST (Inv m n) (tgt.retAttrs m) (fun a s => a.derefOnPtr fty.ret = true ∧ Inv m n s) := by
  unfold CallTarget.retAttrs
  cases hc : tgt.code with
  | fn f =>
    rw [hc] at hcode
    simp only [Code.ty?, Option.map_eq_some_iff] at hcode
    obtain ⟨fn, hf, rfl⟩ := hcode
    simp only [Code.retAttrs, Module.func?_eq hf, pure_bind]
    exact ST.pure _ fun _ h => ⟨Decl.derefOnPtrs_ret (derefOnPtrs_func hm hf).1, h⟩
  | decl d =>
    rw [hc] at hcode
    simp only [Code.ty?, Option.map_eq_some_iff] at hcode
    obtain ⟨dc, hd, rfl⟩ := hcode
    simp only [Code.retAttrs, Module.decl?_eq hd, pure_bind]
    exact ST.pure _ fun _ h => ⟨Decl.derefOnPtrs_ret (derefOnPtrs_decl hm hd), h⟩
  | block => rw [hc] at hcode; simp [Code.ty?] at hcode

/-- A frame that moved past instruction `pc` with its result pushed is placed. -/
theorem placed_step {fn : Func} {fr fr' : FnFrame} {b : Block} (hb : fn.blocks[fr.blk]? = some b)
    (hρ : Env.Typed (b.ctx (fn.inCtx fr.blk) fr.pc) fr.env) {i : Inst}
    (hi : b.insts[fr.pc]? = some i) {v : Val} (hv : v.hasTy i.resultTy = true)
    (h1 : fr'.blk = fr.blk) (h2 : fr'.pc = fr.pc + 1) (h3 : fr'.env = fr.env.push v) :
    fr'.Placed fn := by
  refine ⟨b, h1 ▸ hb, ?_, ?_⟩
  · rw [h2]; exact (List.getElem?_eq_some_iff.mp hi).1
  · rw [h1, h2, h3]; exact hρ.step hi hv

/-- The result of a function, from its declared return type. -/
theorem retOk_fn {c : CallTarget} {f : FnId} {fn : Func} (hc : c.code = .fn f)
    (hf : m.funcs[f]? = some fn) {v : Val} (hv : v.hasTy fn.ty.ret = true) :
    c.RetOk m (.ret v) := fun t ht => by
  rw [hc] at ht; simp [Code.ty?, hf] at ht; subst ht; exact hv

/-- **`fnStep` keeps the frame invariant** (`FrameSteps.fnStep`). -/
theorem ST.fnStep (hm : m.wf = .ok ()) (hC : ConstOk m) (hI : IntrinsicOk cfg m) (hX : InstOk m)
    (hE : EhOk m) (g : Nat)
    (c : CallTarget) (fr : FnFrame) :
    ST (FrameOk m g c (.fn fr)) (IR.fnStep cfg m fr) (StepOk m g c) := by
  refine ST.intro fun s₀ ⟨hc, ⟨fn, hf, b, hb, hpc, hρ⟩, hs₀⟩ => ?_
  have hbIn : b ∈ fn.blocks := Array.mem_of_getElem? hb
  have hdb := (derefOnPtrs_func hm hf).2 b hbIn
  have hgb := gepSigned_block hm hf hb
  unfold IR.fnStep
  rw [Module.func?_eq hf, pure_bind, Func.block?_eq hb, pure_bind]
  dsimp only
  split
  · -- a call instruction
    rename_i cl hi
    have hopds := inst_opds_typed hm hf hb hi
    have hgi : Inst.gepSigned (.call cl) = true := List.all_eq_true.mp hgb.1 _ (List.mem_of_getElem? hi)
    have hshape := inst_shape_ok hm hf hb hi
    simp only [Inst.shapeOk, Check.bind_eq_ok] at hshape
    have hcd : cl.derefOnPtrs = true := by
      have := List.all_eq_true.mp hdb.1 _ (List.mem_of_getElem? hi); simpa [Inst.derefOnPtrs] using this
    have himm' : cl.immArgsPlain = true := by
      have := List.all_eq_true.mp (immArgsPlain_block hm hf hbIn) _ (List.mem_of_getElem? hi)
      simpa [Inst.immArgsPlain] using this
    refine ((ST.beginCall hm hC hI hρ hshape.1 hopds (Inst.gepSigned_opds hgi) hcd himm' fn).pre
      fun s h => h ▸ hs₀).bind
      fun r => ?_
    refine ST.intro fun s₁ ⟨hr, hs₁⟩ => ?_
    cases r with
    | inr v =>
      exact ST.pure _ fun s h => ⟨hc, ⟨fn, hf, placed_step hb hρ hi hr rfl rfl rfl⟩, h ▸ hs₁⟩
    | inl tgt =>
      obtain ⟨fty, hcode, hret, hargs⟩ := hr
      let susp (cr : ParamAttrs) (tl : Bool) : FnFrame :=
        { fn := fr.fn, blk := fr.blk, pc := fr.pc, env := fr.env, tail := tl, site := cl,
          calleeRet := cr, callArgs := tgt.args, copyCharge := cl.copyCharge cfg,
          calleeLate := CalleeLate.of m tgt.args cl.retAttrs.noalias tgt.code }
      have hsusp : ∀ (cr : ParamAttrs) (tl : Bool), cr.derefOnPtr fty.ret = true →
          Susp m c (.fn (susp cr tl)) tgt :=
        fun cr tl hcr => ⟨hc, fn, hf, fty, hcode, b, hb, hret, hcr, hρ, Or.inl ⟨hi, rfl⟩⟩
      have hret : ∀ tl : Bool, ST (Inv m (g + 1)) (CallTarget.retAttrs m tgt >>= fun cr =>
          (Pure.pure (Sum.inr (Sum.inr (tgt, CallFrame.fn (susp cr tl)))) : M StepRes))
          (StepOk m g c) := fun tl =>
        (ST.retAttrs hm hcode).bind fun cr => ST.pure _ fun s ⟨hcr, h⟩ => ⟨hsusp cr tl hcr, h, hargs⟩
      dsimp only
      split
      · exact ((ST.hideFrame fn _ _).bind fun _ => hret _).pre fun s h => h ▸ hs₁
      · exact (hret _).pre fun s h => h ▸ hs₁
  · -- an `alloca`
    rename_i t cw count align sd hi
    have hopds := inst_opds_typed hm hf hb hi
    have hcount : Opd.HasTy m _ count (.int cw) := hopds (count, .int cw) (by simp [Inst.opdTys])
    have hgi := List.all_eq_true.mp hgb.1 _ (List.mem_of_getElem? hi)
    refine ((ST.allocaStep hC hρ _ sd t cw hcount
      (Inst.gepSigned_opds hgi (count, .int cw) (by simp [Inst.opdTys])) align).pre
      fun s h => h ▸ hs₀).bind fun v => ?_
    exact ST.pure _ fun s ⟨hv, h⟩ => ⟨hc, ⟨fn, hf, placed_step hb hρ hi hv rfl rfl rfl⟩, h⟩
  · -- a plain instruction
    rename_i i hnc hna hi
    have hopds := inst_opds_typed hm hf hb hi
    have hshape := inst_shape_ok hm hf hb hi
    have hgi := List.all_eq_true.mp hgb.1 _ (List.mem_of_getElem? hi)
    refine ((ST.checkInstEffect hC hρ hopds (Inst.gepSigned_opds hgi)).pre fun s h => h ▸ hs₀).bind
      fun r => ?_
    obtain ⟨ur, pz⟩ := r
    dsimp only
    refine (hX _ _ i (g + 1) ur cfg.fp _ _ (fun c' h => hnc c' h)
      (fun t cw o a d h => hna t cw o a d h) hopds hshape hgi hρ).bind fun v => ?_
    refine ST.pure_pre fun hv => ?_
    exact (ST.checkCasWrite hC hρ hopds (Inst.gepSigned_opds hgi) v).bind fun _ =>
      (ST.poisonInits pz).bind fun _ => (ST.nosyncLate i).bind fun _ =>
      ST.pure _ fun s h => ⟨hc, ⟨fn, hf, placed_step hb hρ hi hv rfl rfl rfl⟩, h⟩
  · -- the terminator
    rename_i hi
    have hpc' : fr.pc = b.insts.length :=
      Nat.le_antisymm hpc (Nat.not_lt.mp fun h => by rw [List.getElem?_eq_getElem h] at hi; cases hi)
    have hρ' : Env.Typed (fn.endCtx fr.blk) fr.env := by
      rw [Func.endCtx_eq_ctx hb, ← hpc']; exact hρ
    have hopds := term_opds_typed hm hf hb
    have hgo := Term.gepSigned_opds hgb.2 fn.ty.ret
    have hshape := term_shape_ok hm hf hb
    have jumpOk : ∀ (e : Edge), e ∈ b.term.edges (fn.endCtx fr.blk) → e.ctx = fn.endCtx fr.blk →
        e.extra = [] → ST (Inv m (g + 1))
          (IR.takeJump fn fr fr.env [] [] e.jump >>= fun cf => (Pure.pure (Sum.inl cf) : M StepRes))
          (StepOk m g c) := fun e he hctx hext => by
      refine (ST.takeJump hm hC hf hb he hρ' (by rw [hctx]; simpa using hρ') (by rw [hext]; rfl)
        (Term.gepSigned_jump hgb.2 he)).bind fun cf => ?_
      exact ST.pure _ fun s ⟨fr', hcf, hfn, hpl, h⟩ => by
        subst hcf; exact ⟨hfn ▸ hc, ⟨fn, hfn ▸ hf, hpl⟩, h⟩
    split
    · rename_i j hterm
      exact (jumpOk ⟨_, [], Bool.false, j⟩ (by rw [hterm]; simp [Term.edges]) rfl rfl).pre
        fun s h => h ▸ hs₀
    · -- `br i1 c, t, e`
      rename_i co t e hterm
      have hco : Opd.HasTy m _ co (.int 1) := hopds (co, .int 1) (by rw [hterm]; simp [Term.opdTys])
      refine ((ST.opdEval hC hρ' hco (hgo (co, .int 1) (by rw [hterm]; simp [Term.opdTys]))).pre
        fun s h => h ▸ hs₀).bind fun v => ?_
      refine ST.intro fun s₁ ⟨hv, hs₁⟩ => ?_
      refine ((ST.asCond _ hv).pre fun s h => h ▸ hs₁).bind fun cv => ?_
      split
      · exact jumpOk ⟨_, [], Bool.false, t⟩ (by rw [hterm]; simp [Term.edges]) rfl rfl
      · exact jumpOk ⟨_, [], Bool.false, e⟩ (by rw [hterm]; simp [Term.edges]) rfl rfl
    · -- `switch`
      rename_i w co dflt cases hterm
      have hco : Opd.HasTy m _ co (.int w) := hopds (co, .int w) (by rw [hterm]; simp [Term.opdTys])
      refine ((ST.opdEval hC hρ' hco (hgo (co, .int w) (by rw [hterm]; simp [Term.opdTys]))).pre
        fun s h => h ▸ hs₀).bind fun v => ?_
      refine ST.intro fun s₁ ⟨hv, hs₁⟩ => ?_
      refine ((ST.asCond _ hv).pre fun s h => h ▸ hs₁).bind fun cv => ?_
      refine jumpOk ⟨_, [], Bool.false, _⟩ ?_ rfl rfl
      rw [hterm]
      simp only [Term.edges, List.mem_cons, List.mem_map]
      cases hfind : cases.find? (fun x => x.1 == cv) with
      | none => exact Or.inl rfl
      | some x => exact Or.inr ⟨x, List.mem_of_find?_eq_some hfind, rfl⟩
    · -- `ret void`
      rename_i hterm
      have hret : fn.ty.ret = .void := by
        have := hshape; rw [hterm] at this
        simp only [Term.shapeOk, Check.req_eq_ok, beq_iff_eq, Option.isNone_none] at this
        exact (Bool.eq_iff_iff.mp this).mp rfl |> fun h => by simpa using h
      exact ((ST.leave fn fr.env _).pre fun s h => h ▸ hs₀).post fun r s ⟨hr, h⟩ => by
        subst hr; exact ⟨h, retOk_fn hc hf (by rw [hret]; rfl)⟩
    · -- `ret v`
      rename_i o hterm
      have ho : Opd.HasTy m _ o fn.ty.ret := hopds (o, fn.ty.ret) (by rw [hterm]; simp [Term.opdTys])
      refine ((ST.opdEval hC hρ' ho (hgo (o, fn.ty.ret) (by rw [hterm]; simp [Term.opdTys]))).pre
        fun s h => h ▸ hs₀).bind fun v => ?_
      refine ST.pure_pre fun hv => ?_
      refine (ST.checkAttrs_ty (Decl.derefOnPtrs_ret (derefOnPtrs_func hm hf).1) hv).bind fun v' => ?_
      refine ST.pure_pre fun hv' => ?_
      exact (ST.leave fn fr.env _).post fun r s ⟨hr, h⟩ => by
        subst hr; exact ⟨h, retOk_fn hc hf hv'⟩
    · exact ST.ub _
    · -- `resume`
      rename_i eo hterm
      have he : Opd.HasTy m _ eo Ty.lpad := hopds (eo, Ty.lpad) (by rw [hterm]; simp [Term.opdTys])
      refine ((ST.opdEval hC hρ' he (hgo (eo, Ty.lpad) (by rw [hterm]; simp [Term.opdTys]))).pre
        fun s h => h ▸ hs₀).bind fun ev => ?_
      refine ST.pure_pre fun hev => ?_
      refine (hE.1 ev _ hev).bind fun _ => ?_
      exact (ST.leave fn fr.env _).post fun r s ⟨hr, h⟩ => by subst hr; exact ⟨h, hev⟩
    · -- `indirectbr`
      rename_i a targets hterm
      have ha : Opd.HasTy m _ a .ptr := hopds (a, .ptr) (by rw [hterm]; simp [Term.opdTys])
      refine ((ST.opdEval hC hρ' ha (hgo (a, .ptr) (by rw [hterm]; simp [Term.opdTys]))).pre
        fun s h => h ▸ hs₀).bind fun v => ?_
      refine ST.intro fun s₁ ⟨hv, hs₁⟩ => ?_
      obtain ⟨q, rfl⟩ := Typing.ptr_iff.mp hv
      rw [Val.asPtr_ptr, pure_bind]
      split
      · refine ((ST.getAddrs (P := Inv m (g + 1))).pre fun s h => h ▸ hs₁).bind fun L => ?_
        refine ST.intro fun s₂ ⟨_, hs₂⟩ => ?_
        split
        · split
          · exact ST.ub _
          · split
            · rename_i j hj
              exact (jumpOk ⟨_, [], Bool.false, j⟩ (by
                rw [hterm]; simp only [Term.edges, List.mem_map]
                exact ⟨j, List.mem_of_find?_eq_some hj, rfl⟩) rfl rfl).pre fun s h => h ▸ hs₂
            · exact ST.ub _
        · exact ST.ub _
      · -- A pointer without provenance: the code at its address (`StG.codePtrsAt`).
        refine ((ST.get (P := Inv m (g + 1))).pre fun s h => h ▸ hs₁).bind fun _ => ?_
        refine ST.intro fun s₂ ⟨_, hs₂⟩ => ?_
        split
        · exact ST.ub _
        · refine ((ST.getAddrs (P := Inv m (g + 1))).pre fun s h => h ▸ hs₂).bind fun L => ?_
          refine ST.intro fun s₃ ⟨_, hs₃⟩ => ?_
          try dsimp only
          split
          · split
            · exact ST.ub _
            · split
              · rename_i j hj
                exact (jumpOk ⟨_, [], Bool.false, j⟩ (by
                  rw [hterm]; simp only [Term.edges, List.mem_map]
                  exact ⟨j, List.mem_of_find?_eq_some hj, rfl⟩) rfl rfl).pre fun s h => h ▸ hs₃
              · exact ST.ub _
          · exact ST.ub _
        · exact ST.throw (e := .unsupported _) trivial
        · exact ST.throw (e := .unsupported _) trivial
      · exact ST.ub _
    · -- `invoke`
      rename_i cl normal unwind hterm
      have hshape' := hshape
      rw [hterm] at hshape'
      simp only [Term.shapeOk, Check.bind_eq_ok, Check.req_eq_ok] at hshape'
      obtain ⟨hcs, -, hni⟩ := hshape'
      have hopds' : ∀ p ∈ cl.opdTys, Opd.HasTy m _ p.1 p.2 := fun p hp =>
        hopds p (by rw [hterm]; simpa [Term.opdTys] using hp)
      have hcd : cl.derefOnPtrs = true := by
        have := hdb.2; rw [hterm] at this; simpa [Term.derefOnPtrs] using this
      have himm' : cl.immArgsPlain = true := by
        simp only [LLVM2Lean.IR.Call.immArgsPlain]
        split
        · rename_i i hi; simp [hi] at hni
        · rfl
      refine ((ST.beginCall hm hC hI hρ' hcs hopds'
        (fun p hp => hgo p (by rw [hterm]; simpa [Term.opdTys] using hp)) hcd himm' fn).pre
        fun s h => h ▸ hs₀).bind
        fun r => ?_
      refine ST.intro fun s₁ ⟨hr, hs₁⟩ => ?_
      cases r with
      | inr v =>
        have he : (⟨(fn.endCtx fr.blk).push cl.fty.ret, [], Bool.false, normal⟩ : Edge) ∈
            b.term.edges (fn.endCtx fr.blk) := by rw [hterm]; simp [Term.edges]
        refine ((ST.takeJump hm hC hf hb he hρ' (by simpa using hρ'.push hr) rfl
          (Term.gepSigned_jump hgb.2 he)).pre fun s h => h ▸ hs₁).bind fun cf => ?_
        exact ST.pure _ fun s ⟨fr', hcf, hfn, hpl, h⟩ => by
          subst hcf; exact ⟨hfn ▸ hc, ⟨fn, hfn ▸ hf, hpl⟩, h⟩
      | inl tgt =>
        obtain ⟨fty, hcode, hret, hargs⟩ := hr
        refine ((ST.retAttrs hm hcode).pre fun s h => h ▸ hs₁).bind fun cr => ?_
        refine ST.pure _ fun s ⟨hcr, h⟩ => ⟨⟨hc, fn, hf, fty, hcode, b, hb, hret, hcr, hρ,
          Or.inr ⟨hpc', normal, unwind, hterm, rfl⟩⟩, h, hargs⟩

end

end LLVM2Lean.IR.Sound
