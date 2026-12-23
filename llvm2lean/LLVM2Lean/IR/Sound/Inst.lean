import LLVM2Lean.IR.Sound.Atomic

/-!
# The plain instructions: `InstOk`

(docs: types and values, "Values and their types"; instructions, "UB and poison of each memory
instruction")

Every instruction other than a call and an `alloca`, with operands of their declared types and
passing the checker's instruction rules, raises no `illFormed` and returns a value of its result
type (`instOk`), given that constants do (`ConstOk`).
-/

namespace LLVM2Lean.IR.Sound

open LLVM2Lean FVM LLVM2Lean.IR
variable {w : Who}

variable {m : Module} {n : Nat}

/-- `cmpxchgCapture` reads the blocks' records and the state, and may refuse: it keeps any
invariant and raises no `illFormed`. -/
theorem ST.cmpxchgCapture {P : St → Prop} (t : Ty) (c r : Val) :
    ST P (IR.cmpxchgCapture t c r : M Unit) (fun _ s => P s) := by
  unfold IR.cmpxchgCapture
  split
  · refine (ST.fixedR _).bind fun _ => (ST.fixedR _).bind fun _ => ?_
    refine (ST.get.post fun _ _ h => h.2).bind fun _ => ?_
    split
    · exact ST.unsupported _
    · exact ST.pure _ fun _ h => h
  · exact ST.pure _ fun _ h => h

/-- `Ty.gepPathOkS` on the literal indices gives the run-time walk. -/
theorem walkOk_of_pathS : ∀ (t : Ty) (sidxs : List (Option Int)) (is : List Int),
    t.gepPathOkS sidxs = true → ListRel (fun so i => ∀ k, so = some k → i = k) sidxs is →
    t.WalkOk is
  | _, [], [], _, _ => trivial
  | .arr _ e, _ :: ss, _ :: is, h, .cons _ hr => walkOk_of_pathS e ss is h hr
  | .vec _ e, _ :: ss, _ :: is, h, .cons _ hr => walkOk_of_pathS e ss is h hr
  | .struct p fs, some k :: ss, i :: is, h, .cons hk hr => by
    simp only [Ty.gepPathOkS, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h0, h⟩ := h
    have hik := hk k rfl
    subst hik
    split at h
    · rename_i e he; exact ⟨h0, e, he, walkOk_of_pathS e ss is h hr⟩
    · cases h
  | .struct _ _, none :: _, _ :: _, h, _ => by simp [Ty.gepPathOkS] at h
  | .void, _ :: _, _, h, _ | .int _, _ :: _, _, h, _ | .fp _, _ :: _, _, h, _
  | .ptr _, _ :: _, _, h, _ => by simp [Ty.gepPathOkS] at h

/-- A run-time index agrees with the literal's run-time value (`idx64`). -/
def SidxMatch (so : Option Int) (r : (w : Nat) × PVal w) : Prop :=
  ∀ k, so = some k → ∀ (b : BitVec r.1), r.2 = .val b → (idx64 b).1 = k

theorem gepBits_nil : gepBits [] = some [] := rfl

theorem gepBits_cons_val {w : Nat} (b : BitVec w) (rt : List ((w : Nat) × PVal w)) :
    gepBits (⟨w, .val b⟩ :: rt) = (gepBits rt).map (idx64 b :: ·) := by
  simp only [gepBits, List.mapM_cons]
  cases rt.mapM (fun ⟨_, x⟩ => match x with | .val b => some (idx64 b) | .poison => none) <;> rfl

theorem gepBits_cons_poison {w : Nat} (rt : List ((w : Nat) × PVal w)) :
    gepBits (⟨w, .poison⟩ :: rt) = none := rfl

theorem gepBits_rel {α : Type} {f : α → Option Int} :
    ∀ {xs : List α} {rt : List ((w : Nat) × PVal w)} {bits : List (Int × Bool × Bool)},
    ListRel (fun x r => SidxMatch (f x) r) xs rt → gepBits rt = some bits →
    ListRel (fun so i => ∀ k, so = some k → i = k) (xs.map f) (bits.map (·.1))
  | [], [], bits, .nil, h => by rw [gepBits_nil] at h; cases h; exact .nil
  | x :: xs, ⟨w, v⟩ :: rt, bits, .cons hx hr, h => by
    cases v with
    | poison => rw [gepBits_cons_poison] at h; cases h
    | val b =>
      rw [gepBits_cons_val] at h
      cases hrest : gepBits rt with
      | none => rw [hrest] at h; cases h
      | some rest =>
        rw [hrest] at h; cases h
        exact .cons (fun k hk => hx k hk b rfl) (gepBits_rel hr hrest)

theorem _root_.LLVM2Lean.IR.ListRel.drop_one {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β}
    (h : ListRel R as bs) : ListRel R (as.drop 1) (bs.drop 1) := by
  cases h with
  | nil => exact .nil
  | cons _ h => simpa using h

/-- The index operands of a `getelementptr` evaluate to integers of their widths; a literal to
its own value. -/
theorem ST.gepIdxs (hC : ConstOk m) {Γ : Ctx} {ρ : Env} (hρ : Env.Typed Γ ρ) :
    ∀ (idxs : List (Nat × Opd)), (∀ p ∈ idxs, Opd.HasTy m Γ p.2 (.int p.1)) →
      (∀ p ∈ idxs, p.2.gepSigned = true) →
      ST (Inv m n) (idxs.mapM fun (p : Nat × Opd) => do
          return (⟨p.1, ← (← p.2.eval ρ).asInt p.1⟩ : (w : Nat) × PVal w))
        (fun rt s => ListRel (fun (p : Nat × Opd) r => SidxMatch p.2.sidx? r) idxs rt ∧ Inv m n s) :=
  fun idxs ht hg => ST.mapM_list (Inv m n) _ fun ⟨w, o⟩ hp => by
    have hto := ht _ hp
    by_cases hlit : ∃ w' k, o = .const (.int w' k)
    · obtain ⟨w', k, rfl⟩ := hlit
      have hw : w' = w := by
        obtain ⟨-, -, h⟩ := hto; simp only [Const.ty, Ty.int.injEq] at h; exact h
      subst hw
      simp only [Opd.eval_const, Const.eval_int, pure_bind, Val.asInt_int]
      refine ST.pure _ fun _ h => ⟨fun k' hk' b hb => ?_, h⟩
      simp only [Opd.sidx?, Const.sidx?, Option.some.injEq] at hk'
      cases hb
      simp [idx64, hk']
    · refine (ST.opdEval hC hρ hto (hg _ hp)).bind fun v => ST.pure_pre fun hv => ?_
      obtain ⟨x, rfl⟩ := Typing.int_iff.mp hv
      rw [Val.asInt_int, pure_bind]
      refine ST.pure _ fun _ h => ⟨fun k hk => ?_, h⟩
      exfalso
      cases o with
      | loc _ => simp [Opd.sidx?] at hk
      | const c =>
        cases c <;> simp [Opd.sidx?, Const.sidx?] at hk
        exact hlit ⟨_, _, rfl⟩

/-- A conditional on a `Bool` at the head of a program, each branch under its case: what the
volatile checks of `Inst.exec` take apart one at a time (`vol_prelude`, `vol_ptr`), leaving the
conditionals of the rest in place. -/
theorem ST.ite_vol {α : Type} {P : St → Prop} {c : Bool} {x y : M α} {Q : α → St → Prop}
    (hx : c = Bool.true → ST P x Q) (hy : c = Bool.false → ST P y Q) :
    ST P (if c = Bool.true then x else y) Q := by
  cases c
  · exact hy rfl
  · exact hx rfl

/-- **A volatile access's checks** (`volatilePre`): its decided UB, then `unsupported`, then a
`sideeffect` event and an environment answer that may end the run with a trap; the state kept,
but for the answer's tick. -/
theorem ST.volatilePre {m : Module} {n : Nat} (okTy : Bool) (what : String) (p : PPtr) (k a : Nat)
    (acc : Mem.Access) : ST (Inv m n) (IR.volatilePre okTy what p k a acc) (fun _ s => Inv m n s) := by
  unfold IR.volatilePre
  refine ST.bind (R := fun _ s => Inv m n s) ?_ fun _ => ?_
  · split
    · exact ST.ub _
    · split
      · exact ST.ub _
      · exact ST.pure _ fun _ h => h
    · refine (ST.get.post fun _ _ h => h.2).bind fun _ => ?_
      split
      · exact ST.map (Q := fun _ s => Inv m n s) (ST.checkR _ _ _ _)
      · refine (ST.fixedR _).bind fun _ => ?_
        split
        · exact ST.pure _ fun _ h => h
        · exact ST.ub _
  · refine (ST.get.post fun _ _ h => h.2).bind fun _ => ?_
    split
    · exact ST.unsupported _
    split
    · exact ST.unsupported _
    split
    · exact ST.unsupported _
    · refine (ST.emit _).bind fun _ => ?_
      refine (ST.chooseEnv.post fun _ s ⟨s₀, h, hs⟩ => hs ▸ h.bump _).bind fun _ => ?_
      exact ST.ite_vol (fun _ => ST.throw (e := .trap) trivial) (fun _ => ST.pure _ fun _ h => h)

/-- **A volatile access's checks** (`Inst.exec`, `volatilePre`) after its pointer, under
`if vol`; a plain access has none. Leaves the rest of the access in both branches. -/
local macro "vol_pre" : tactic => `(tactic|
  refine ST.ite_vol (fun _ => (ST.volatilePre _ _ _ _ _ _).bind fun _ => ?_) (fun _ => ?_))

/-- **A read-modify-write's refusal of bytes a `memory(write)` activation has not written**
(`unless ur.isEmpty`): `Mem.deref`'s UB, the access check, then `unsupported`. Leaves the rest. -/
local macro "ur_pre" : tactic => `(tactic|
  refine ST.ite_vol (fun _ => ?_) (fun _ => (ST.derefPtr _ _ _).bind fun _ =>
    (ST.map (Q := fun _ s => Inv _ _ s) (ST.checkR _ _ _ _)).bind fun _ => ST.unsupported_bind _))

/-- **An `inttoptr` result's resolved contributor** (`provRes`): the address table and the
contributors' blocks' fixed fields read, nothing raised, a value of the cast's type (a pointer
stays a pointer). -/
theorem ST.provRes {P : St → Prop} (ρ : Env) (sl : I2PSlice) {v : Val} {t : Ty}
    (hv : v.hasTy t = true) :
    ST P (IR.provRes ρ sl v : M Val) (fun v' s => v'.hasTy t = true ∧ P s) := by
  unfold IR.provRes
  split
  · exact ST.pure _ fun _ h => ⟨hv, h⟩
  · refine (ST.getAddrs.post fun _ _ h => h.2).bind fun as => ?_
    refine (ST.mapM_list P (fun _ _ => True) fun q _ =>
      (ST.fixedOf _).post fun _ _ h => ⟨trivial, h⟩).bind fun ks => ?_
    refine ST.pure_pre fun _ => ST.pure _ fun _ h => ⟨?_, h⟩
    cases t <;> simp_all [Val.hasTy]
  · exact ST.pure _ fun _ h => ⟨hv, h⟩

/-- **The plain instructions** (`InstOk`), given the constants (`ConstOk`). -/
theorem instOk (hC : ConstOk m) : InstOk m := by
  intro Γ ρ i n ur fp sl tgt hnc hna hopds hshape hgi hρ
  have hgo := Inst.gepSigned_opds hgi
  have ev : ∀ o t, (o, t) ∈ i.opdTys →
      ST (Inv m n) (o.eval ρ) (fun v s => v.hasTy t = true ∧ Inv m n s) :=
    fun o t h => ST.opdEval hC hρ (hopds _ h) (hgo _ h)
  cases i with
  | bin op fl w a b lanes =>
    simp only [Inst.exec]
    refine (ev a (.intOrVec w lanes) (by simp [Inst.opdTys])).bind fun x => ST.pure_pre fun hx => ?_
    refine (ev b (.intOrVec w lanes) (by simp [Inst.opdTys])).bind fun y => ST.pure_pre fun hy => ?_
    exact ST.binOpIntOrVec op fl w lanes hx hy
  | icmp p ss t a b =>
    simp only [Inst.shapeOk, Check.bind_eq_ok, Check.req_eq_ok] at hshape
    simp only [Inst.exec]
    refine (ev a t (by simp [Inst.opdTys])).bind fun x => ST.pure_pre fun hx => ?_
    refine (ev b t (by simp [Inst.opdTys])).bind fun y => ST.pure_pre fun hy => ?_
    exact ST.icmpVal p ss hshape.1 hx hy
  | cast op fl src dst a =>
    simp only [Inst.shapeOk, Check.req_eq_ok] at hshape
    simp only [Inst.exec]
    refine (ev a src (by simp [Inst.opdTys])).bind fun x => ST.pure_pre fun hx => ?_
    exact (ST.castVal hshape hx).bind fun v => ST.pure_pre fun hv => ST.provRes ρ sl hv
  | fbin op fl f a b cs =>
    simp only [Inst.exec]
    refine (ev a (.fp f) (by simp [Inst.opdTys])).bind fun x => ST.pure_pre fun hx => ?_
    refine (ev b (.fp f) (by simp [Inst.opdTys])).bind fun y => ST.pure_pre fun hy => ?_
    exact ST.fbinCVal fp op fl f cs
      (fun o t h => ev o t (by simp only [Inst.opdTys]; exact List.mem_append_right _ h)) hx hy
  | fneg fl f a =>
    simp only [Inst.exec]
    refine (ev a (.fp f) (by simp [Inst.opdTys])).bind fun x => ST.pure_pre fun hx => ?_
    exact ST.fnegVal fp fl f hx
  | fcmp p fl f a b =>
    simp only [Inst.exec]
    refine (ev a (.fp f) (by simp [Inst.opdTys])).bind fun x => ST.pure_pre fun hx => ?_
    refine (ev b (.fp f) (by simp [Inst.opdTys])).bind fun y => ST.pure_pre fun hy => ?_
    exact ST.fcmpVal p fl f hx hy
  | fcast op fl nn src dst a =>
    simp only [Inst.shapeOk, Check.req_eq_ok] at hshape
    simp only [Inst.exec]
    refine (ev a src (by simp [Inst.opdTys])).bind fun x => ST.pure_pre fun hx => ?_
    exact ST.fcastVal fp hshape hx
  | select ct t c a b =>
    simp only [Inst.shapeOk, Check.req_eq_ok] at hshape
    simp only [Inst.exec]
    refine (ev c ct (by simp [Inst.opdTys])).bind fun x => ST.pure_pre fun hx => ?_
    refine (ev a t (by simp [Inst.opdTys])).bind fun y => ST.pure_pre fun hy => ?_
    refine (ev b t (by simp [Inst.opdTys])).bind fun z => ST.pure_pre fun hz => ?_
    exact ST.select hshape hx hy hz
  | freeze t a =>
    simp only [Inst.exec]
    refine (ev a t (by simp [Inst.opdTys])).bind fun x => ST.pure_pre fun hx => ?_
    exact ST.freezeVal.post fun v s ⟨h1, h2⟩ => ⟨h1 t hx, h2⟩
  | extractValue t a is =>
    simp only [Inst.shapeOk, Check.req_eq_ok, Bool.and_eq_true] at hshape
    obtain ⟨⟨⟨-, -⟩, -⟩, hp⟩ := hshape
    obtain ⟨t', ht'⟩ := Option.isSome_iff_exists.mp hp
    simp only [Inst.exec, Inst.resultTy, ht', Option.getD_some]
    refine (ev a t (by simp [Inst.opdTys])).bind fun x => ST.pure_pre fun hx => ?_
    exact ST.extractValue is hx ht'
  | insertValue t a et v is =>
    simp only [Inst.shapeOk, Check.req_eq_ok, Bool.and_eq_true, beq_iff_eq] at hshape
    obtain ⟨-, hp⟩ := hshape
    simp only [Inst.exec, Inst.resultTy]
    refine (ev a t (by simp [Inst.opdTys])).bind fun x => ST.pure_pre fun hx => ?_
    refine (ev v et (by simp [Inst.opdTys])).bind fun y => ST.pure_pre fun hy => ?_
    exact ST.insertValue is hx hp hy
  | extractElement t v iw idx =>
    simp only [Inst.shapeOk, Check.req_eq_ok, Bool.and_eq_true] at hshape
    simp only [Inst.exec, Inst.resultTy]
    refine (ev v t (by simp [Inst.opdTys])).bind fun x => ST.pure_pre fun hx => ?_
    refine (ev idx (.int iw) (by simp [Inst.opdTys])).bind fun y => ST.pure_pre fun hy => ?_
    exact ST.extractElement hshape.1 hx hy
  | insertElement t v e iw idx =>
    simp only [Inst.shapeOk, Check.req_eq_ok, Bool.and_eq_true] at hshape
    simp only [Inst.exec, Inst.resultTy]
    refine (ev v t (by simp [Inst.opdTys])).bind fun x => ST.pure_pre fun hx => ?_
    refine (ev e t.vecElt (by simp [Inst.opdTys])).bind fun y => ST.pure_pre fun hy => ?_
    refine (ev idx (.int iw) (by simp [Inst.opdTys])).bind fun z => ST.pure_pre fun hz => ?_
    exact ST.insertElement hshape.1 hx hy hz
  | shuffleVector t a b mask =>
    simp only [Inst.exec, Inst.resultTy]
    refine (ev a t (by simp [Inst.opdTys])).bind fun x => ST.pure_pre fun hx => ?_
    refine (ev b t (by simp [Inst.opdTys])).bind fun y => ST.pure_pre fun hy => ?_
    refine ST.shuffle ?_ hx hy
    simp only [Inst.shapeOk] at hshape
    split at hshape
    · simpa [Check.req_eq_ok] using hshape
    · simp [fail] at hshape
  | bitextract t bt src off =>
    simp only [Inst.shapeOk, Check.req_eq_ok, Bool.and_eq_true] at hshape
    obtain ⟨w, rfl⟩ : ∃ w, bt = .byte w := by cases bt <;> simp_all
    simp only [Inst.exec, Inst.resultTy]
    refine (ev src (.byte w) (by simp [Inst.opdTys])).bind fun x => ST.pure_pre fun hx => ?_
    refine (ev off (.int 32) (by simp [Inst.opdTys])).bind fun y => ST.pure_pre fun hy => ?_
    exact ST.bitextractVal hx hy
  | bitinsert bt t base v off =>
    simp only [Inst.shapeOk, Check.req_eq_ok, Bool.and_eq_true] at hshape
    obtain ⟨w, rfl⟩ : ∃ w, bt = .byte w := by cases bt <;> simp_all
    simp only [Inst.exec, Inst.resultTy]
    refine (ev base (.byte w) (by simp [Inst.opdTys])).bind fun x => ST.pure_pre fun hx => ?_
    refine (ev v t (by simp [Inst.opdTys])).bind fun _ => ST.pure_pre fun _ => ?_
    refine (ev off (.int 32) (by simp [Inst.opdTys])).bind fun z => ST.pure_pre fun hz => ?_
    exact ST.bitinsertVal hx hz
  | alloca t cw o a d => exact absurd rfl (hna t cw o a d)
  | load t p a vol md ao sp =>
    simp only [Inst.exec, Inst.resultTy]
    refine (ev p (.ptr sp.via) (by simp [Inst.opdTys])).bind fun x => ST.pure_pre fun hx => ?_
    obtain ⟨q, rfl⟩ := Typing.ptr_iff.mp hx
    rw [Val.asPtr_ptr, pure_bind]
    refine (ST.resolveR q _ _ _).bind fun r => ?_
    vol_pre
    all_goals
      split
      · refine (ST.get.post fun _ _ h => h.2).bind fun s => ?_
        rw [pure_bind]
        refine (ST.loadViaMaskedB s.addrBarSet sp t r.1 _ ur).bind fun v => ST.pure_pre fun hv => ?_
        exact (ST.mdApply md v).post fun v' s ⟨h1, h2⟩ => ⟨h1 t hv, h2⟩
      · rw [pure_bind]
        refine (ST.loadViaMaskedB [] sp t r.1 _ ur).bind fun v => ST.pure_pre fun hv => ?_
        exact (ST.mdApply md v).post fun v' s ⟨h1, h2⟩ => ⟨h1 t hv, h2⟩
  | store t v p a vol ao sp =>
    simp only [Inst.exec, Inst.resultTy]
    refine (ev v t (by simp [Inst.opdTys])).bind fun x => ST.pure_pre fun hx => ?_
    refine (ev p (.ptr sp.via) (by simp [Inst.opdTys])).bind fun y => ST.pure_pre fun hy => ?_
    obtain ⟨q, rfl⟩ := Typing.ptr_iff.mp hy
    rw [Val.asPtr_ptr, pure_bind]
    refine (ST.resolveR q _ _ _).bind fun r => ?_
    vol_pre
    all_goals exact (ST.storeVia hx sp r.1 _).bind fun _ => ST.pure _ fun _ h => ⟨rfl, h⟩
  | gep fl t base idxs as =>
    simp only [Inst.exec, Inst.resultTy]
    refine (ev base (.ptr as) (by simp [Inst.opdTys])).bind fun x => ST.pure_pre fun hx => ?_
    obtain ⟨q, rfl⟩ := Typing.ptr_iff.mp hx
    rw [Val.asPtr_ptr, pure_bind]
    refine (ST.gepIdxs hC hρ idxs (fun p hp => hopds (p.2, .int p.1) (by
        simp only [Inst.opdTys, List.mem_cons, List.mem_map]; exact Or.inr ⟨p, hp, rfl⟩))
      (fun p hp => hgo (p.2, .int p.1) (by
        simp only [Inst.opdTys, List.mem_cons, List.mem_map]; exact Or.inr ⟨p, hp, rfl⟩))).bind
      fun rt => ST.pure_pre fun hrt => ?_
    refine (ST.gep fl t q rt fun bits hbits => ?_).bind fun _ => ST.pure _ fun _ h => ⟨rfl, h⟩
    have hpath : t.gepPathOkS ((idxs.drop 1).map (·.2.sidx?)) = true := by
      simp only [LLVM2Lean.IR.Inst.gepSigned, Bool.and_eq_true] at hgi; exact hgi.2
    have hrel := (gepBits_rel hrt hbits).drop_one
    rw [← List.map_drop] at hrel
    exact walkOk_of_pathS t _ _ hpath (by simpa using hrel)
  | cmpxchg t p c nw a w vol s f sc sp =>
    have ht : t = .ptr ∨ ∃ w, t = .int w := by
      cases t with
      | int w => exact Or.inr ⟨w, rfl⟩
      | ptr as =>
        cases as with
        | zero => exact Or.inl rfl
        | succ _ => simp [Inst.shapeOk, Check.req_eq_ok] at hshape
      | _ => simp [Inst.shapeOk, Check.req_eq_ok] at hshape
    simp only [Inst.exec, Inst.resultTy]
    refine (ev p .ptr (by simp [Inst.opdTys])).bind fun x => ST.pure_pre fun hx => ?_
    obtain ⟨q, rfl⟩ := Typing.ptr_iff.mp hx
    rw [Val.asPtr_ptr, pure_bind]
    refine (ST.resolveR q _ _ _).bind fun r => ?_
    vol_pre
    all_goals ur_pre
    all_goals
      refine (ev c t (by simp [Inst.opdTys])).bind fun y => ST.pure_pre fun hy => ?_
      refine (ev nw t (by simp [Inst.opdTys])).bind fun z => ST.pure_pre fun hz => ?_
      split
      · simp only [pure_bind]
        exact (ST.chooseInt.post fun _ s ⟨s₀, h, hs⟩ => hs ▸ h.bump _).bind fun _ =>
          (ST.rmw ((cmpxchgUpd_ok ht hy hz).via sp _) _ _).bind fun _ =>
            (ST.cmpxchgCapture _ _ _).bind fun _ => ST.pure _ fun _ h => h
      · simp only [pure_bind]
        exact (ST.rmw ((cmpxchgUpd_ok ht hy hz).via sp _) _ _).bind fun _ =>
          (ST.cmpxchgCapture _ _ _).bind fun _ => ST.pure _ fun _ h => h
  | atomicrmw op t p v a vol ao sp =>
    have hop : op.tyOk t = true := by
      revert hshape; simp only [Inst.shapeOk, Check.req_eq_ok, Bool.and_eq_true]
      exact fun h => h.1.1.1
    simp only [Inst.exec, Inst.resultTy]
    refine (ev p .ptr (by simp [Inst.opdTys])).bind fun x => ST.pure_pre fun hx => ?_
    obtain ⟨q, rfl⟩ := Typing.ptr_iff.mp hx
    rw [Val.asPtr_ptr, pure_bind]
    refine (ST.resolveR q _ _ _).bind fun r => ?_
    vol_pre
    all_goals ur_pre
    all_goals
      refine (ev v t (by simp [Inst.opdTys])).bind fun y => ST.pure_pre fun hy => ?_
      have hc := (ST.chooseInt (P := Inv m n)).post fun _ s ⟨s₀, h, hs⟩ => hs ▸ h.bump _
      split
      · exact hc.bind fun _ => ST.rmw ((rmwFpUpd_ok hy).via sp _) _ _
      · exact hc.bind fun _ => ST.rmw ((rmwFpUpd_ok hy).via sp _) _ _
      · refine ST.rmw ((rmwIntUpd_ok hop ?_ hy).via sp _) _ _
        rintro (rfl | rfl) <;> cases t <;> simp_all [RmwOp.tyOk]
  | fence ao =>
    simp only [Inst.exec, Inst.resultTy]
    exact ST.pure _ fun _ h => ⟨rfl, h⟩
  | call c => exact absurd rfl (hnc c)

end LLVM2Lean.IR.Sound
