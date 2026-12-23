import LLVM2Lean.IR.Sound.Operand

/-!
# Calls: attributes, arguments and results

(docs: attributes and operand bundles, "Where attributes are checked")

The boundary checks of a call raise no `illFormed` and keep values typed: `checkAttrs`,
`checkAttrsAll` (given `dereferenceable` only on pointers), `evalCallArgs`, `callResult`,
`poisonInitializes`; the "based on" roots of an activation (`bindRoots`, `finalizeInit`).
-/

namespace LLVM2Lean.IR.Sound

open LLVM2Lean FVM LLVM2Lean.IR
variable {w : Who}

variable {P : St → Prop}

theorem deref_zero_of_derefBytes {a : ParamAttrs} (h : a.derefBytes = 0) : a.deref = 0 := by
  simp only [ParamAttrs.derefBytes] at h; omega

/-- A conditional on a `Bool`: each branch under its case. -/
theorem ST.ite_bool {α : Type} {c : Bool} {x y : M α} {Q : α → St → Prop}
    (hx : c = Bool.true → ST P x Q) (hy : c = Bool.false → ST P y Q) :
    ST P (if c = Bool.true then x else y) Q := by
  cases c
  · exact hy rfl
  · exact hx rfl

/-- The `dereferenceable` read of a boundary pointer (`checkDerefBytes`): UB or nothing, the state
unchanged; renaming `Mem.check`'s UB keeps it UB. -/
theorem ST.checkDerefBytes {w attr : String} {p : Ptr} {k : Nat} :
    ST P (IR.checkDerefBytes w attr p k) (fun _ s => P s) := by
  rw [IR.checkDerefBytes_mem]
  refine ST.memRead fun s hs => ?_
  cases hc : s.mem.check p k 1 .read with
  | ok _ => simpa [Except.map, Except.mapError] using hs
  | error e =>
    have h := (Mem.check_noIll p k 1 .read).out e hc
    cases e <;> simp_all [Except.map, Except.mapError, NotIll]

theorem ST.checkAttrs {w : String} {a : ParamAttrs} {v : Val} {t : Ty}
    (ha : a.derefOnPtr t = true) (hv : v.hasTy t = true) :
    ST P (IR.checkAttrs w a v) (fun v' s => SameTy v v' ∧ P s) := by
  have hv₀ : ((if a.rangeEmpty = true then v.poisonInts else v).noFPClass a.nofpclass).hasTy t =
      true := by
    refine SameTy.noFPClass _ _ t ?_
    split
    · exact poisonInts_sameTy v t hv
    · exact hv
  have hs₀ :
      SameTy v ((if a.rangeEmpty = true then v.poisonInts else v).noFPClass a.nofpclass) := by
    refine SameTy.trans ?_ (SameTy.noFPClass _ _)
    split
    · exact poisonInts_sameTy v
    · exact SameTy.refl v
  unfold IR.checkAttrs
  dsimp only
  split
  · exact (ST.unsupported _).bind (R := fun _ _ => False) fun _ => ST.false fun _ h => h
  refine (ST.applyPoison _ _).bind fun v' => ?_
  refine ST.intro fun s₀ ⟨hsame, hP⟩ => ?_
  have ht := hsame t hv₀
  have fin : ST (fun s => s = s₀) (Pure.pure v' : M Val) (fun v'' s => SameTy v v'' ∧ P s) :=
    ST.pure _ fun s h => ⟨hs₀.trans hsame, h ▸ hP⟩
  split
  · exact ST.ub_bind _
  split
  · rename_i hneed
    have htp : t = .ptr := by
      simp only [ParamAttrs.derefOnPtr, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at ha
      rcases ha with ⟨⟨h1, h2⟩, -⟩ | h
      · exact absurd (by simp [deref_zero_of_derefBytes h1, h2]) hneed
      · exact h
    subst htp
    obtain ⟨q, rfl⟩ := Typing.ptr_iff.mp ht
    split
    · split
      · exact fin
      · exact ST.checkDerefBytes.bind (R := fun _ s => s = s₀) fun _ => fin
    · split
      · exact fin
      · split
        · exact ST.ub_bind _
        · split
          · exact ST.ub_bind _
          · refine (ST.resolveP _ _ _).bind fun _ => ?_
            split
            · exact ST.checkDerefBytes.bind (R := fun _ s => s = s₀) fun _ => ST.unsupported_bind _
            · exact ST.unsupported_bind _
    · exact ST.ub_bind _
    · rename_i _ _ hx
      exact absurd rfl (hx q)
  · exact fin

theorem foldl_frames {α : Type} (f : Mem → α → Mem) (hf : ∀ mm a, (f mm a).frames = mm.frames) :
    ∀ (l : List α) (mm : Mem), (l.foldl f mm).frames = mm.frames
  | [], _ => rfl
  | a :: l, mm => by rw [List.foldl_cons, foldl_frames f hf l, hf]

theorem writeBytes_frames (mm : Mem) (b : BlockId) (o : Nat) (bs : List Byte) :
    (mm.writeBytes b o bs).frames = mm.frames := by
  simp [Mem.writeBytes]

/-- The bytes a read sees poison (`Mem.maskUnread`) leave the frames alone. -/
theorem maskUnread_frames (mm : Mem) (p : PPtr) (ur : List Nat) :
    (mm.maskUnread p ur).frames = mm.frames := by
  unfold Mem.maskUnread
  split
  · rfl
  · split
    · exact foldl_frames _ (fun mm y => writeBytes_frames mm _ y _) _ mm
    · rfl

/-- So do the copies of such bytes (`Mem.maskCopied`). -/
theorem maskCopied_frames (mm : Mem) (d s : PPtr) (ur : List Nat) :
    (mm.maskCopied d s ur).frames = mm.frames := by
  unfold Mem.maskCopied
  split
  · exact maskUnread_frames _ _ _
  · rfl

theorem ST.checkEffect {m : Module} {k : Nat} (p : PPtr) (n : Nat) (write defer : Bool) :
    ST (Inv m k) (IR.checkEffect p n write defer) (fun _ s => Inv m k s) := by
  unfold IR.checkEffect
  simp only [checkForeign_mem, pure_bind]
  refine ST.get.bind fun s₁ => ?_
  refine ST.intro fun s₀ ⟨h₁, hs₀⟩ => ?_
  subst h₁
  split
  · exact ST.pure _ fun s h => h ▸ hs₀
  · split
    · split
      · split
        · split
          · exact ST.ub _
          · exact ST.pure _ fun s h => h ▸ hs₀
          · refine (ST.modify (Q := fun _ s => Inv m k s) fun s hs => ?_).bind fun _ => ?_
            · subst hs; exact hs₀.setActs _
            · exact ST.pure _ fun _ h => h
        · exact ST.ub _
      · exact ST.pure _ fun s h => h ▸ hs₀
      · refine (ST.modify (Q := fun _ s => Inv m k s) fun s hs => ?_).bind fun _ => ?_
        · subst hs; exact hs₀.setActs _
        · exact ST.pure _ fun _ h => h
    · exact ST.pure _ fun s h => h ▸ hs₀

/-- `checkEffect` with its mask dropped (a write's, `[]`). -/
theorem ST.checkEffect_discard {m : Module} {k : Nat} (p : PPtr) (n : Nat) (write : Bool) :
    ST (Inv m k) (discard (IR.checkEffect p n write)) (fun _ s => Inv m k s) :=
  ST.map (Q := fun _ s => Inv m k s) (ST.checkEffect p n write Bool.false)

/-- After a read, its unmarked `initializes` bytes (`poisonInits`): nothing is written. -/
theorem ST.poisonInits {m : Module} {k : Nat} (z : Option InitPz) :
    ST (Inv m k) (IR.poisonInits z) (fun _ s => Inv m k s) := by
  rcases z with _ | ⟨b, sz, offs, nr⟩
  · exact ST.pure _ fun _ h => h
  · cases nr with
    | none => exact ST.pure _ fun _ h => h
    | some w => exact ST.ub _

/-- The effect check of a read (`checkRead`). -/
theorem ST.checkRead {m : Module} {k : Nat} (p : PPtr) (n : Nat) :
    ST (Inv m k) (IR.checkRead p n) (fun _ s => Inv m k s) := by
  unfold IR.checkRead
  refine ST.get.bind fun s₁ => ?_
  exact ((ST.checkEffect p n Bool.false Bool.true).pre fun _ h => h.2).bind fun _ =>
    ST.pure _ fun _ h => h

/-- The effect check of a write (`checkWrite`). -/
theorem ST.checkWrite {m : Module} {k : Nat} (p : PPtr) (n : Nat) :
    ST (Inv m k) (IR.checkWrite p n) (fun _ s => Inv m k s) := by
  unfold IR.checkWrite
  exact (ST.checkEffect p n Bool.true Bool.false).bind fun _ => ST.pure _ fun _ h => h

/-- The effect check of an atomic write (`checkAtomicWrite`). -/
theorem ST.checkAtomicWrite {m : Module} {k : Nat} (p : PPtr) (n : Nat) :
    ST (Inv m k) (IR.checkAtomicWrite p n) (fun _ s => Inv m k s) := by
  unfold IR.checkAtomicWrite
  refine ST.get.bind fun s₁ => ?_
  split
  · exact ST.ub_bind _
  · exact ((ST.checkWrite p n).pre fun _ h => h.2)

/-- The effect check of a `cmpxchg`'s read (`checkRmw`). -/
theorem ST.checkRmw {m : Module} {k : Nat} (p : PPtr) (n : Nat) :
    ST (Inv m k) (IR.checkRmw p n) (fun _ s => Inv m k s) := by
  unfold IR.checkRmw
  refine (ST.checkRead p n).bind fun r => ?_
  obtain ⟨ur, pz⟩ := r
  dsimp only
  exact (ST.poisonInits pz).bind fun _ => ST.pure _ fun _ h => h

/-- The effect check of an `atomicrmw` (`checkAtomicRmw`). -/
theorem ST.checkAtomicRmw {m : Module} {k : Nat} (p : PPtr) (n : Nat) :
    ST (Inv m k) (IR.checkAtomicRmw p n) (fun _ s => Inv m k s) := by
  unfold IR.checkAtomicRmw
  refine (ST.checkRead p n).bind fun r => ?_
  obtain ⟨ur, pz⟩ := r
  dsimp only
  split
  · exact ST.ub_bind _
  · exact (ST.checkEffect p n Bool.true Bool.false).bind fun _ => ST.pure _ fun _ h => h

/-- The read of a `writable` argument's store-back: the caller's read through it. -/
theorem ST.storeBackRead {m : Module} {k : Nat} (p : Ptr) (need : Nat) :
    ST (Inv m k) (IR.storeBackRead p need) (fun _ s => Inv m k s) := by
  unfold IR.storeBackRead
  split
  · exact ST.pure _ fun _ h => h
  refine ST.get.bind fun s₁ => ?_
  refine ST.intro fun s₀ ⟨h₁, hs₀⟩ => ?_
  subst h₁
  split
  · exact ST.pure _ fun s h => h ▸ hs₀
  split
  · exact (ST.checkEffect _ _ _ _).pre fun s h => h ▸ hs₀
  · exact ST.pure _ fun s h => h ▸ hs₀

/-- What the check pass leaves (`ArgPre`) makes a value satisfying `P` in the write pass
(`makeCopies`): the value itself, the copy's pointer wherever it is placed, the store-back's
pointer. -/
def _root_.LLVM2Lean.IR.ArgPre.Sat (P : Val → Prop) : ArgPre → Prop
  | .val v => P v
  | .copy .. => ∀ q : Ptr, P (.ptr (.val q))
  | .storeBack p _ _ => P (.ptr (.val p))
  | .refused _ => True

theorem _root_.LLVM2Lean.IR.ArgPre.Sat.mono {P Q : Val → Prop} (h : ∀ v, P v → Q v) :
    ∀ {x : ArgPre}, x.Sat P → x.Sat Q
  | .val _, hx => h _ hx
  | .copy .., hx => fun q => h _ (hx q)
  | .storeBack .., hx => h _ hx
  | .refused _, _ => trivial

theorem haveTys_of_listRel : ∀ {args : List Arg} {vs : List Val},
    ListRel (fun a v => v.hasTy a.ty = true) args vs → Val.haveTys vs (args.map (·.ty)) = true
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons h hs => by simp [Val.haveTys, h, haveTys_of_listRel hs]

/-- A `byval` copy's read the caller's rights forbid (`byvalForbidden`): an error or nothing, the
state unchanged. -/
theorem ST.byvalForbidden {P : St → Prop} (p : Ptr) (n al : Nat) :
    ST P (IR.byvalForbidden p n al) (fun _ s => P s) := by
  unfold IR.byvalForbidden
  simp only [checkForeign_mem, pure_bind]
  refine (ST.get).bind fun s₀ => ?_
  refine ST.ite_bool (fun _ => ?_) (fun _ => ST.pure _ fun _ (h : s₀ = _ ∧ P _) => h.2)
  refine (ST.map (Q := fun _ s => P s)
    ((ST.checkR p n al .read).pre fun s (h : s₀ = s ∧ P s) => h.2)).bind fun _ => ?_
  repeat' (first
    | exact ST.ub _
    | exact ST.ub_bind _
    | exact ST.unsupported _
    | exact ST.unsupported_bind _
    | exact ST.pure _ fun _ h => h
    | refine (ST.pure () fun _ h => h).bind (R := fun _ s => P s) fun _ => ?_
    | rw [pure_bind]
    | split)

set_option maxHeartbeats 400000 in
/-- The ABI attributes on a dereferenceable boundary pointer, in the check pass (`abiCheck`): the
callee will receive a pointer (the argument, or its `byval` copy). -/
theorem ST.abiCheck {m : Module} {n : Nat} (w : String) (as : List ParamAttrs) (need : Nat)
    (p : Ptr) {t : Ty} (ht : ∀ q : Ptr, (Val.ptr (.val q)).hasTy t = true) :
    ST (Inv m n) (IR.abiCheck w as need p)
      (fun x s => x.Sat (·.hasTy t = true) ∧ Inv m n s) := by
  have hcheck : ∀ (sz al : Nat) (acc : Mem.Access),
      ST (Inv m n) (IR.checkR p sz al acc : M _) (fun _ s => Inv m n s) :=
    fun sz al acc => ST.checkR p sz al acc
  have hc : ∀ {n al : Nat} {bs : List Byte} {pz : Option InitPz} {src : Ptr},
      (ArgPre.copy n al bs pz src).Sat (·.hasTy t = true) :=
    fun _ => ht _
  have hs : ∀ {k : Nat} {mask : List Nat}, (ArgPre.storeBack p k mask).Sat (·.hasTy t = true) :=
    ht p
  have hv : (ArgPre.val (.ptr (.val p))).Sat (·.hasTy t = true) := ht p
  have hr : ∀ {why : String}, (ArgPre.refused why).Sat (·.hasTy t = true) := trivial
  unfold IR.abiCheck
  simp only [access_mem, memAccess_byvalBytes]
  try dsimp only
  repeat' (first
    | with_reducible exact ST.unsupported_bind _
    | with_reducible exact ST.unsupported _
    | with_reducible refine (ST.forIn_list (fun _ s => Inv m n s) fun a _ _ => ?_).bind fun _ => ?_
    | with_reducible refine (ST.checkEffect _ _ _ _).bind fun _ => ?_
    | with_reducible refine (ST.checkRead _ _).bind fun _ => ?_
    | with_reducible refine (ST.storeBackRead _ _).bind fun _ => ?_
    | with_reducible refine (ST.byvalForbidden _ _ _).bind fun _ => ?_
    | with_reducible refine (ST.map (Q := fun _ s => Inv m n s) (hcheck _ _ _)).bind fun bs => ?_
    | with_reducible refine (ST.memRead_inv (R := fun _ => True)
        (fun _ _ => Mem.byvalBytes_noIll _ _ _) fun _ _ _ _ => trivial).bind fun bs => ?_
    | with_reducible exact ST.pure _ fun _ h => h
    | with_reducible exact ST.pure _ fun _ h => ⟨hc, h.2⟩
    | with_reducible exact ST.pure _ fun _ h => ⟨hc, h⟩
    | with_reducible exact ST.pure _ fun _ h => ⟨hs, h⟩
    | with_reducible exact ST.pure _ fun _ h => ⟨hv, h⟩
    | with_reducible exact ST.pure _ fun _ h => ⟨hr, h⟩
    | rw [pure_bind]
    | split
    | refine (ST.map (Q := fun _ s => Inv m n s) (hcheck _ _ _)).bind fun _ => ?_)

/-- `dereferenceable` and the ABI attributes on a boundary value of type `t`: no `illFormed` when a
nonzero size implies a pointer; the callee receives a value of the same type. -/
theorem ST.checkDeref {m : Module} {n : Nat} {w : String} {d o : Nat} {v : Val} {t : Ty}
    {as : List ParamAttrs} (hneed : max d o ≠ 0 ∨ as.any (·.byval.isSome) = true → t = .ptr)
    (hv : v.hasTy t = true) {pend : Bool} :
    ST (Inv m n) (IR.checkDeref w d o v as pend) (fun v' s => SameTy v v' ∧ Inv m n s) := by
  unfold IR.checkDeref
  dsimp only
  by_cases hn : (decide (max d o ≠ 0) || as.any (·.byval.isSome)) = true
  · rw [ite_eq_left hn]
    have ht := hneed (by
      simp only [Bool.or_eq_true, decide_eq_true_eq, ne_eq] at hn
      exact hn)
    subst ht
    obtain ⟨q, rfl⟩ := Typing.ptr_iff.mp hv
    cases q with
    | val p =>
      dsimp only
      split
      · exact ST.pure _ fun _ h => ⟨SameTy.refl _, h⟩
      · exact ST.checkDerefBytes.bind (R := fun _ s => Inv m n s) fun _ =>
          ST.pure _ fun _ h => ⟨SameTy.refl _, h⟩
    | noprov _ =>
      dsimp only
      repeat' (first
        | exact ST.pure _ fun _ h => ⟨SameTy.refl _, h⟩
        | exact ST.ub _
        | exact ST.ub_bind _
        | exact ST.unsupported _
        | exact ST.unsupported_bind _
        | refine (ST.pure () fun _ h => h).bind (R := fun _ s => Inv m n s) fun _ => ?_
        | refine (ST.resolveP _ _ _).bind (R := fun _ s => Inv m n s) fun _ => ?_
        | refine ST.checkDerefBytes.bind (R := fun _ s => Inv m n s) fun _ => ?_
        | rw [pure_bind]
        | split)
    | poison => exact ST.ub _
  · simp only [hn]
    exact ST.pure _ fun _ h => ⟨SameTy.refl _, h⟩

/-- The largest of a field over a list of attributes is nonzero only if some attribute's is. -/
theorem foldl_max_ne_zero {as : List ParamAttrs} {f : ParamAttrs → Nat} :
    ∀ {n : Nat}, as.foldl (fun n a => max n (f a)) n ≠ 0 → n ≠ 0 ∨ ∃ a ∈ as, f a ≠ 0 := by
  induction as with
  | nil => intro n h; exact Or.inl h
  | cons a as ih =>
    intro n h
    rcases ih h with h | ⟨b, hb, hfb⟩
    · by_cases hn : n = 0
      · right; refine ⟨a, List.mem_cons_self .., ?_⟩; simp [hn] at h; exact h
      · exact Or.inl hn
    · exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, hfb⟩

/-- A dereferenceable size over attributes that are all on pointers is nonzero only on a
pointer. -/
theorem derefNeed_ptr {as : List ParamAttrs} {t : Ty} (ha : ∀ a ∈ as, a.derefOnPtr t = true) :
    max (as.foldl (fun n a => max n a.derefBytes) 0) (as.foldl (fun n a => max n a.derefOrNull) 0) ≠ 0 →
      t = .ptr := by
  have hd : ∀ (f : ParamAttrs → Nat), (∀ a, a.derefBytes = 0 → a.derefOrNull = 0 → f a = 0) →
      as.foldl (fun n a => max n (f a)) 0 ≠ 0 → t = .ptr := fun f hf hn => by
    rcases foldl_max_ne_zero hn with h0 | ⟨a, ha', hfa⟩
    · exact absurd rfl h0
    · have := ha a ha'
      simp only [ParamAttrs.derefOnPtr, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at this
      rcases this with ⟨⟨h1, h2⟩, -⟩ | h
      · exact absurd (hf a h1 h2) hfa
      · exact h
  intro hn
  by_cases h1 : as.foldl (fun n a => max n a.derefBytes) 0 = 0
  · rw [h1, Nat.zero_max] at hn
    exact hd (·.derefOrNull) (fun _ _ h => h) hn
  · exact hd (·.derefBytes) (fun _ h _ => h) h1

/-- A `byval` among attributes that are all on pointers is on a pointer. -/
theorem byvalNeed_ptr {as : List ParamAttrs} {t : Ty} (ha : ∀ a ∈ as, a.derefOnPtr t = true) :
    as.any (·.byval.isSome) = true → t = .ptr := by
  intro h
  obtain ⟨a, ha', hb⟩ := List.any_eq_true.mp h
  have := ha a ha'
  simp only [ParamAttrs.derefOnPtr, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at this
  rcases this with ⟨-, h3⟩ | h
  · simp_all
  · exact h

theorem ST.checkAttrsAll {m : Module} {n : Nat} {w : String} {as : List ParamAttrs} {md : ValMd}
    {v : Val} {t : Ty} (ha : ∀ a ∈ as, a.derefOnPtr t = true) (hv : v.hasTy t = true)
    {pend : Bool} :
    ST (Inv m n) (IR.checkAttrsAll w as md v pend) (fun v' s => v'.hasTy t = true ∧ Inv m n s) := by
  unfold IR.checkAttrsAll
  refine (ST.forIn_list (fun _ s => Inv m n s) fun a _ _ => ?_).bind fun _ => ?_
  · split
    · split
      · exact ST.pure _ fun _ h => h
      · exact ST.unsupported_bind _
    · exact ST.pure _ fun _ h => h
  refine ((ST.foldlM_list (fun v' s => v'.hasTy t = true ∧ Inv m n s) (b := v) fun a _ v' => ?_).pre
    fun s h => ⟨hv, h⟩).bind fun v' => ?_
  · refine ST.pure_pre fun h => ?_
    refine (ST.applyPoison _ _).post fun v2 s ⟨hsame, hs⟩ => ⟨hsame t ?_, hs⟩
    refine SameTy.noFPClass _ _ t ?_
    split
    · exact poisonInts_sameTy _ t h
    · exact h
  refine ST.pure_pre fun h => ?_
  refine (ST.applyPoison md v').bind fun v2 => ?_
  refine ST.intro fun s₁ ⟨hsame, hs₁⟩ => ?_
  have ht := hsame t h
  have hK : ST (fun s => s = s₁) (IR.checkDeref w (as.foldl (fun n a => max n a.derefBytes) 0)
      (as.foldl (fun n a => max n a.derefOrNull) 0) v2 as pend)
      (fun v' s => v'.hasTy t = true ∧ Inv m n s) :=
    ((ST.checkDeref (fun h => h.elim (derefNeed_ptr ha) (byvalNeed_ptr ha)) ht).pre
      fun s h => h ▸ hs₁).post fun v3 s ⟨h1, h2⟩ => ⟨h1 t ht, h2⟩
  dsimp only
  split
  · exact ST.ub_bind _
  refine ST.ite_bool (fun _ => ?_) fun _ => hK
  split
  · refine (ST.fixedR _).bind fun _ => ?_
    split
    · exact ST.ub_bind _
    · exact hK
  · simp only [pure_bind]
    split
    · exact ST.ub_bind _
    · exact hK

/-- What the check pass leaves for an argument the call does not act on (`argPre`) fits the
argument's type: its value, or a refusal. -/
theorem argPre_sat {w : String} {as : List ParamAttrs} {v : Val} {t : Ty}
    (hv : v.hasTy t = true) : (argPre w as v).Sat (·.hasTy t = true) := by
  unfold argPre
  split
  · split
    · trivial
    · exact hv
  · exact hv

/-- The ABI attributes of an argument of type `t` in the check pass (`checkAbi`). -/
theorem ST.checkAbi {m : Module} {n : Nat} {w : String} {as : List ParamAttrs} {v : Val} {t : Ty}
    (hv : v.hasTy t = true) :
    ST (Inv m n) (IR.checkAbi w as v) (fun x s => x.Sat (·.hasTy t = true) ∧ Inv m n s) := by
  unfold IR.checkAbi
  split
  · split
    · split
      · exact ST.abiCheck _ _ _ _ fun q => by cases t <;> simp_all [Val.hasTy]
      · exact ST.pure _ fun _ h => ⟨hv, h⟩
    · exact ST.pure _ fun _ h => ⟨argPre_sat hv, h⟩
  · exact ST.pure _ fun _ h => ⟨argPre_sat hv, h⟩

/-- One argument of type `t` in the check pass (`checkArg`). -/
theorem ST.checkArg {m : Module} {n : Nat} {w : String} {as : List ParamAttrs} {v : Val} {t : Ty}
    (ha : ∀ a ∈ as, a.derefOnPtr t = true) (hv : v.hasTy t = true) :
    ST (Inv m n) (IR.checkArg w as v) (fun x s => x.Sat (·.hasTy t = true) ∧ Inv m n s) := by
  unfold IR.checkArg
  refine (ST.checkAttrsAll ha hv).bind fun v' => ?_
  refine ST.pure_pre fun hv' => ?_
  exact ST.checkAbi hv'

/-- The check pass of a call's arguments: what it leaves fits the arguments' declared types. -/
theorem ST.checkCallArgs {m : Module} {Γ : Ctx} {ρ : Env} {n : Nat} (hC : ConstOk m)
    (hρ : Env.Typed Γ ρ) {ps : List ParamAttrs} :
    ∀ (i : Nat) (args : List Arg), (∀ a ∈ args, Opd.HasTy m Γ a.val a.ty) →
      (∀ a ∈ args, a.val.gepSigned = true) →
      (∀ a ∈ args, a.attrs.derefOnPtr a.ty = true) →
      (∀ (j : Nat) (a : Arg), args[j]? = some a → (ps.getD (i + j) {}).derefOnPtr a.ty = true) →
      ST (Inv m n) (checkCallArgs ρ ps i args)
        (fun xs s => ListRel (fun a x => x.Sat (·.hasTy a.ty = true)) args xs ∧ Inv m n s)
  | _, [], _, _, _, _ => ST.pure [] fun _ h => ⟨.nil, h⟩
  | i, ⟨t, o, a⟩ :: as, ho, hg, ha, hps => by
    unfold IR.checkCallArgs
    refine (ST.opdEval hC hρ (ho _ (List.mem_cons_self ..)) (hg _ (List.mem_cons_self ..))).bind
      fun v => ?_
    refine ST.pure_pre fun hv => ?_
    refine (ST.checkArg (t := t) (fun a' ha' => ?_) hv).bind fun x => ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha'
      rcases ha' with rfl | rfl
      · exact ha _ (List.mem_cons_self ..)
      · simpa using hps 0 ⟨t, o, a⟩ rfl
    refine ST.pure_pre fun hx => ?_
    refine (ST.checkCallArgs hC hρ (i + 1) as (fun a h => ho a (List.mem_cons_of_mem _ h))
      (fun a h => hg a (List.mem_cons_of_mem _ h))
      (fun a h => ha a (List.mem_cons_of_mem _ h)) (fun j a h => ?_)).bind fun xs => ?_
    · have := hps (j + 1) a (by simpa using h)
      rwa [show i + (j + 1) = i + 1 + j by omega] at this
    exact ST.pure _ fun _ ⟨h1, h2⟩ => ⟨.cons hx h1, h2⟩

/-- The store-backs' write checks. -/
theorem ST.checkStoreBacks {m : Module} {n : Nat} :
    ∀ xs : List ArgPre, ST (Inv m n) (IR.checkStoreBacks xs) (fun _ s => Inv m n s)
  | [] => ST.pure _ fun _ h => h
  | .val _ :: xs => by unfold IR.checkStoreBacks; exact ST.checkStoreBacks xs
  | .copy .. :: xs => by unfold IR.checkStoreBacks; exact ST.checkStoreBacks xs
  | .storeBack _ k _ :: xs => by
    unfold IR.checkStoreBacks
    dsimp only
    split
    · exact ST.checkStoreBacks xs
    · exact (ST.checkEffect_discard _ _ _).bind fun _ => ST.checkStoreBacks xs
  | .refused _ :: xs => by unfold IR.checkStoreBacks; exact ST.checkStoreBacks xs

/-- The refusals the checks left pending: an error or nothing. -/
theorem ST.raiseRefused {m : Module} {n : Nat} (pend : Option String) :
    ∀ xs : List ArgPre, ST (Inv m n) (IR.raiseRefused pend xs) (fun _ s => Inv m n s)
  | [] => by
    unfold IR.raiseRefused
    split
    · exact ST.unsupported _
    · exact ST.pure _ fun _ h => h
  | .val _ :: xs => by unfold IR.raiseRefused; exact ST.raiseRefused pend xs
  | .copy .. :: xs => by unfold IR.raiseRefused; exact ST.raiseRefused pend xs
  | .storeBack .. :: xs => by unfold IR.raiseRefused; exact ST.raiseRefused pend xs
  | .refused _ :: _ => by unfold IR.raiseRefused; exact ST.unsupported _

/-- The write pass of a call's arguments: the values are related to the arguments by `R` when
what the check pass left is (`ArgPre.Sat`). -/
theorem ST.makeCopies {m : Module} {n : Nat} {R : Arg → Val → Prop} (pre : List ArgPre) :
    ∀ (args : List Arg) (xs : List ArgPre), ListRel (fun a x => x.Sat (R a)) args xs →
      ST (Inv m n) (IR.makeCopies pre xs) (fun vs s => ListRel R args vs ∧ Inv m n s)
  | [], [], .nil => by unfold IR.makeCopies; exact ST.pure _ fun _ h => ⟨.nil, h⟩
  | a :: args, x :: xs, .cons hx hxs => by
    have rest : ∀ v, R a v →
        ST (Inv m n) (IR.makeCopies pre xs >>= fun vs => (Pure.pure (v :: vs) : M (List Val)))
        (fun vs s => ListRel R (a :: args) vs ∧ Inv m n s) :=
      fun v hv => (ST.makeCopies pre args xs hxs).bind fun vs =>
        ST.pure _ fun _ ⟨h1, h2⟩ => ⟨.cons hv h1, h2⟩
    cases x with
    | val v => unfold IR.makeCopies; exact rest v hx
    | copy sz al bs pz src =>
      unfold IR.makeCopies
      simp only [access_mem, memAccess_allocCopy]
      -- A copy the store-backs that overlap it change is `unsupported`.
      refine ST.bind (R := fun _ s => Inv m n s) ?_ fun bs' => ?_
      · split
        · exact ST.pure _ fun _ h => h
        · exact ST.unsupported _
      refine (ST.chooseInt.post fun _ s ⟨s₀, h, hs⟩ => hs ▸ h.bump _).bind fun c => ?_
      refine (ST.liftMem_inv (R := fun _ => True) (k := n)
          (fun _ _ => Mem.allocCopy_noIll _ _ _ _)
          fun s q mm hs h => ⟨trivial, by rw [Mem.allocCopy_frames h, hs.frames]⟩).bind
          fun q => ?_
      rw [stackWrite_noteCopy]
      refine ((ST.memWrite_ok
          (f := fun mm => { mm with copies := (mm.frames.length, q.blk) :: mm.copies })
          fun _ => rfl).pre fun _ h => h.2).bind fun _ => ?_
      exact (ST.poisonInits pz).bind fun _ => rest _ (hx q)
    | storeBack p sz mask =>
      unfold IR.makeCopies
      simp only [access_mem, memAccess_storeBack]
      exact (ST.memWrite_ok fun mm => by rw [maskUnread_frames]).bind fun _ => rest _ hx
    | refused why =>
      unfold IR.makeCopies
      exact ST.unsupported _

/-- The stack charge of a call's `byval` copies moves `used` alone. -/
theorem ST.chargeCopies {m : Module} {n : Nat} (cfg : SemCfg) (k : Nat) :
    ST (Inv m n) (IR.chargeCopies cfg k) (fun _ s => Inv m n s) := by
  unfold IR.chargeCopies
  simp only [stackWrite_charge]
  try dsimp only
  split
  · exact ST.pure _ fun _ h => h
  · exact ST.memWrite_inv (fun _ _ => Mem.charge_noIll _ _)
      fun s mm hs h => by rw [Mem.charge_frames h, hs.frames]

/-- Giving the charge back moves `used` alone. -/
theorem ST.releaseCopies {m : Module} {n : Nat} (k : Nat) :
    ST (Inv m n) (IR.releaseCopies k) (fun _ s => Inv m n s) := by
  unfold IR.releaseCopies
  simp only [stackWrite_uncharge]
  try dsimp only
  split
  · exact ST.pure _ fun _ h => h
  · exact ST.memWrite_ok (f := fun mm => { mm with used := mm.used - k }) fun _ => rfl

/-- The arguments of a call, checked against the call site's and the callee's attributes `ps`,
are values of the arguments' declared types. -/
theorem ST.evalCallArgs {m : Module} {Γ : Ctx} {ρ : Env} {n : Nat} (cfg : SemCfg) (k : Nat)
    (hC : ConstOk m)
    (hρ : Env.Typed Γ ρ) {ps : List ParamAttrs} (i : Nat) (args : List Arg)
    (ho : ∀ a ∈ args, Opd.HasTy m Γ a.val a.ty) (hg : ∀ a ∈ args, a.val.gepSigned = true)
    (ha : ∀ a ∈ args, a.attrs.derefOnPtr a.ty = true)
    (hps : ∀ (j : Nat) (a : Arg), args[j]? = some a → (ps.getD (i + j) {}).derefOnPtr a.ty = true)
    {pend : Option String} :
    ST (Inv m n) (evalCallArgs cfg k ρ ps i args pend)
      (fun vs s => Val.haveTys vs (args.map (·.ty)) = true ∧ Inv m n s) := by
  unfold IR.evalCallArgs
  refine (ST.checkCallArgs hC hρ i args ho hg ha hps).bind fun xs => ?_
  refine ST.pure_pre fun hxs => ?_
  exact (ST.checkStoreBacks xs).bind fun _ => (ST.raiseRefused pend xs).bind fun _ =>
    (ST.chargeCopies cfg k).bind fun _ =>
    (ST.makeCopies xs args xs hxs).post fun _ _ ⟨h1, h2⟩ => ⟨haveTys_of_listRel h1, h2⟩

theorem ST.freeCopy {m : Module} {n : Nat} (v : Val) :
    ST (Inv m n) (IR.freeCopy v) (fun _ s => Inv m n s) := by
  unfold IR.freeCopy
  rw [stackWrite_dropCopy]
  exact (show ST (Inv m n) (IR.memWrite fun mm => .ok (mm.freeCopy v)) (fun _ s => Inv m n s) from
    ST.memWrite_ok fun mm => by simp).bind fun _ =>
      ST.memWrite_ok
        (f := fun mm => { mm with copies := mm.copies.filter (fun c => v.copyBlk? != some c.2) })
        fun _ => rfl

theorem ST.poisonArg {m : Module} {n : Nat} (dead : Option Nat) (v : Val) :
    ST (Inv m n) (IR.poisonArg dead v) (fun _ s => Inv m n s) := by
  show ST (Inv m n) (IR.memWrite fun mm => .ok (mm.poisonArg dead v)) _
  exact ST.memWrite_ok fun mm => by simp

theorem ST.poisonParam {m : Module} {n : Nat} (a : ParamAttrs) (unwind : Bool) (x : Option Val) :
    ST (Inv m n) (IR.poisonParam a unwind x) (fun _ s => Inv m n s) :=
  ST.memWrite_ok fun mm => by
    unfold ParamAttrs.poisonMem
    repeat' split
    all_goals simp

/-- A defined function's `dead_on_*` parameter at its exit (`poisonRecorded`): the recorded runs
poisoned, each a `poisonArg`. -/
theorem ST.poisonRecorded {m : Module} {n : Nat} (i : Nat) (a : ParamAttrs) (unwind : Bool)
    (x : Option Val) : ST (Inv m n) (IR.poisonRecorded i a unwind x) (fun _ s => Inv m n s) := by
  unfold IR.poisonRecorded
  refine ST.get.bind fun s₁ => ?_
  refine ST.intro fun s₀ ⟨h₁, hs₀⟩ => ?_
  subst h₁
  split
  · exact ST.unsupported _
  · refine (show ST (Inv m n) _ (fun _ s => Inv m n s) from ?_).pre fun s h => h ▸ hs₀
    refine ST.bind (R := fun _ s => Inv m n s) ?_ fun _ => ST.pure _ fun _ h => h
    refine ST.forIn_list (fun _ s => Inv m n s) fun z _ _ => ?_
    rcases z with ⟨o, c⟩
    exact (ST.poisonArg _ _).bind fun _ => ST.pure _ fun _ h => h

/-- A call-site argument when the call ends (`argAtExit`): its `byval` copy freed, or its dead
memory poisoned. -/
theorem ST.poisonDead {m : Module} {n : Nat} (a : ParamAttrs) (unwind : Bool) (x : Val) :
    ST (Inv m n) (IR.poisonDead a unwind x) (fun _ s => Inv m n s) := by
  unfold IR.poisonDead
  split
  · exact ST.poisonArg _ x
  · exact ST.pure _ fun _ h => h

theorem ST.argAtExit {m : Module} {n : Nat} (a : ParamAttrs) (unwind : Bool) (x : Val) :
    ST (Inv m n) (IR.argAtExit a unwind x) (fun _ s => Inv m n s) := by
  unfold IR.argAtExit
  split
  · exact ST.freeCopy x
  · split
    · exact ST.poisonArg _ x
    · exact ST.pure _ fun _ h => h

/-- The end of a call's arguments after it returned (`returned`, `byval` copies freed,
`dead_on_return` memory poisoned). -/
theorem ST.checkReturnedArgs {m : Module} {n : Nat} (ret : Ty) (v : Val) :
    ∀ (args : List Arg) (xs : List Val),
      ST (Inv m n) (IR.checkReturnedArgs ret v args xs) (fun _ s => Inv m n s)
  | [], _ => ST.pure _ fun _ h => h
  | _ :: _, [] => ST.pure _ fun _ h => h
  | ⟨t, _, a⟩ :: as, x :: xs => by
    unfold IR.checkReturnedArgs
    repeat' (first
      | exact ST.ub_bind _
      | exact ST.checkReturnedArgs ret v as xs
      | refine (ST.argAtExit _ _ x).bind fun _ => ?_
      | refine (ST.freeCopy x).bind fun _ => ?_
      | refine (ST.poisonArg _ x).bind fun _ => ?_
      | split)

/-- The end of a call's arguments after it unwound (`dead_on_*` memory poisoned). -/
theorem ST.unwindArgs {m : Module} {n : Nat} :
    ∀ (args : List Arg) (xs : List Val), ST (Inv m n) (IR.unwindArgs args xs) (fun _ s => Inv m n s)
  | [], _ => ST.pure _ fun _ h => h
  | _ :: _, [] => ST.pure _ fun _ h => h
  | ⟨t, _, a⟩ :: as, x :: xs => by
    unfold IR.unwindArgs
    repeat' (first
      | exact ST.unwindArgs as xs
      | refine (ST.poisonDead _ _ x).bind fun _ => ?_
      | refine (ST.pure _ fun _ h => h).bind fun _ => ?_
      | split)

/-- The `byval` copies of a call that unwound, freed. -/
theorem ST.unwindCopies {m : Module} {n : Nat} :
    ∀ (args : List Arg) (xs : List Val),
      ST (Inv m n) (IR.unwindCopies args xs) (fun _ s => Inv m n s)
  | [], _ => ST.pure _ fun _ h => h
  | _ :: _, [] => ST.pure _ fun _ h => h
  | ⟨t, _, a⟩ :: as, x :: xs => by
    unfold IR.unwindCopies
    repeat' (first
      | exact ST.unwindCopies as xs
      | refine (ST.argAtExit _ _ x).bind fun _ => ?_
      | refine (ST.pure _ fun _ h => h).bind fun _ => ?_
      | split)

/-- The check of a result against the activation's `captures` (`StG.retCaptured`, in `leave`)
keeps every state predicate: it reads the state, then is UB or nothing. -/
theorem ST.retCapturedM {P : St → Prop} (c : Bool) (v : Val) :
    ST P ((if c then (do
      if StG.retCaptured (← (MonadState.get : M St)) v then IR.ub retCapturedWhy)
      else Pure.pure () : M Unit)) (fun _ s => P s) := by
  split
  · refine ST.get.bind fun _ => ST.intro fun s₀ ⟨_, hs₀⟩ => ?_
    split
    · exact ST.ub _
    · exact ST.pure _ fun s h => h ▸ hs₀
  · exact ST.pure _ fun _ h => h

/-- A call's result back in its caller keeps the type of the call. -/
theorem ST.callResult {m : Module} {n : Nat} {c : Call} {callee : ParamAttrs} {args : List Val}
    {late : CalleeLate}
    {v : Val} (hv : v.hasTy c.fty.ret = true) (h1 : callee.derefOnPtr c.fty.ret = true)
    (h2 : c.retAttrs.derefOnPtr c.fty.ret = true) :
    ST (Inv m n) (IR.callResult c callee args v late)
      (fun v' s => v'.hasTy c.fty.ret = true ∧ Inv m n s) := by
  unfold IR.callResult
  dsimp only
  split
  · exact ST.ub_bind _
  refine (ST.checkReturnedArgs _ _ _ _).bind fun _ => ?_
  refine (ST.checkAttrsAll (fun a ha => ?_) hv).bind fun w => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact h1
    · exact h2
  · repeat' (first
      | exact ST.throw_bind trivial
      | exact ST.unsupported _
      | exact ST.pure _ fun _ h => h
      | refine (ST.pure () fun _ h => h).bind fun _ => ?_
      | split)

/-- The poisoning of an external call's `initializes` bytes at its return writes bytes only. -/
theorem ST.poisonInitializes {m : Module} {n : Nat} (pr : ParamShadow) :
    ST (Inv m n) (IR.poisonInitializes pr) (fun _ s => Inv m n s) := by
  unfold IR.poisonInitializes
  split
  · exact ST.pure _ fun _ h => h
  refine (ST.fixedOf pr.blk).bind fun _ => ?_
  split
  · refine ST.bind (R := fun _ s => Inv m n s) ?_ fun _ => ST.pure _ fun _ h => h
    refine ST.forIn_list (fun _ s => Inv m n s) fun x _ _ => ?_
    refine ST.bind (R := fun _ s => Inv m n s) ?_ fun _ => ST.pure _ fun _ h => h
    refine ST.forIn_list (fun _ s => Inv m n s) fun y _ _ => ?_
    refine ST.bind (R := fun _ s => Inv m n s) ?_ fun _ => ST.pure _ fun _ h => h
    refine ST.forIn_list (fun _ s => Inv m n s) fun z _ _ => ?_
    rcases z with ⟨o, k⟩
    simp only [access_mem, memAccess_poisonRun]
    refine (ST.memWrite fun s hs => ?_).bind fun _ => ST.pure _ fun _ h => h
    exact hs.setMem (by simp [hs.frames])
  · exact ST.pure _ fun _ h => h

/-! ### "Based on" roots -/

theorem ParamShadow.finalize_frames (pr : ParamShadow) (mm : Mem) :
    (pr.finalize mm).frames = mm.frames := by
  unfold ParamShadow.finalize
  split
  · split
    · rfl
    · exact foldl_frames _ (fun _ _ => foldl_frames _ (fun _ _ => foldl_frames _
        (fun _ _ => writeBytes_frames _ _ _ _) _ _) _ _) _ _
  · rfl

/-- The `initializes` poison judged as writes at a return (`checkFinalize`): effect checks, the
activations set. -/
theorem ST.checkFinalize {m : Module} {n : Nat} (pr : ParamShadow) (x : Option Val) :
    ST (Inv m n) (IR.checkFinalize pr x) (fun _ s => Inv m n s) := by
  unfold IR.checkFinalize
  split
  · refine ST.get.bind fun s₁ => ?_
    refine ST.intro fun s₀ ⟨h₁, hs₀⟩ => ?_
    subst h₁
    dsimp only
    repeat' (first
      | exact ST.pure _ fun s h => h ▸ hs₀
      | split)
    refine (ST.modify (Q := fun _ s => Inv m n s) fun s h => ?_).bind fun _ => ?_
    · subst h; exact ⟨hs₀.1.setActs _, hs₀.2⟩
    refine ST.bind (R := fun _ s => Inv m n s) ?_ fun _ => ST.modify fun s h => ⟨h.1.setActs _, h.2⟩
    refine ST.forIn_list (fun _ s => Inv m n s) fun z _ _ => ?_
    rcases z with ⟨g, c⟩
    exact (ST.checkEffect_discard _ _ _).bind fun _ => ST.pure _ fun _ h => h
  · exact ST.pure _ fun _ h => h

/-- The `initializes` finalization at a return writes bytes only, after its effect checks. -/
theorem ST.finalizeInit {m : Module} {n : Nat} (i : Nat) (x : Option Val) :
    ST (Inv m n) (IR.finalizeInit i x) (fun _ s => Inv m n s) := by
  unfold IR.finalizeInit
  refine ST.get.bind fun s₁ => ?_
  refine ST.intro fun s₀ ⟨h₁, hs₀⟩ => ?_
  subst h₁
  split
  · split
    · split
      · exact ST.unsupported _
      · refine ((ST.checkFinalize _ _).pre fun s h => h ▸ hs₀).bind fun _ => ?_
        exact ST.memWrite_ok fun mm => by rw [ParamShadow.finalize_frames]
    · exact ST.pure _ fun s h => h ▸ hs₀
  · exact ST.pure _ fun s h => h ▸ hs₀

/-- **A function's parameters at its exit** (`exitParams`): dead memory poisoned, `initializes`
shadows finalized. -/
theorem ST.exitParams {m : Module} {n : Nat} (fin unwind : Bool) (arg : Nat → Option Val) :
    ∀ (ps : List ParamAttrs) (i : Nat),
      ST (Inv m n) (IR.exitParams fin unwind arg ps i) (fun _ s => Inv m n s)
  | [], _ => ST.pure _ fun _ h => h
  | a :: as, i => by
    unfold IR.exitParams
    dsimp only
    repeat' (first
      | exact ST.exitParams fin unwind arg as (i + 1)
      | refine (ST.poisonParam _ _ _).bind fun _ => ?_
      | refine (ST.poisonRecorded _ _ _ _).bind fun _ => ?_
      | refine (ST.finalizeInit _ _).bind fun _ => ?_
      | split)

/-- The arguments with their roots have the arguments' types. -/
theorem rootArgs_rel (cfg : SemCfg) (kinds : Bool) (acts : List Act) (act : Nat) :
    ∀ (i : Nat) (pairs : List (Val × ParamAttrs)),
      ListRel SameTy (pairs.map (·.1)) (rootArgs cfg kinds acts act i pairs).1
  | _, [] => .nil
  | i, (v, a) :: rest => by
    have ih := rootArgs_rel cfg kinds acts act (i + 1) rest
    simp only [List.map_cons, rootArgs]
    split
    · split
      · exact .cons (SameTy.ptr _ _) ih
      · exact .cons (SameTy.refl _) ih
    · exact .cons (SameTy.refl _) ih

/-- **The roots of an activation** keep the invariant and the arguments' types. -/
theorem ST.bindRoots {m : Module} {n : Nat} (cfg : SemCfg) (eff : MemEffects)
    (ps : List ParamAttrs) (args : List Val) :
    ST (Inv m n) (IR.bindRoots cfg eff ps args) (fun vs s => ListRel SameTy args vs ∧ Inv m n s) := by
  have hfst : (args.zip (ps ++ List.replicate args.length ({} : ParamAttrs))).map (·.1) = args :=
    List.map_fst_zip (by simp)
  unfold IR.bindRoots
  dsimp only
  split
  · refine ST.get.bind fun s₁ => ?_
    refine ST.intro fun s₀ ⟨h₁, hs₀⟩ => ?_
    subst h₁
    split
    · split
      · refine (ST.modify (Q := fun _ s => Inv m n s) fun s hs => ?_).bind fun _ => ?_
        · subst hs
          exact ⟨⟨hs₀.1.1, hs₀.1.2, hs₀.1.3, hs₀.1.4, hs₀.1.5, hs₀.1.6⟩, hs₀.2⟩
        · refine ST.pure _ fun _ h => ⟨?_, h⟩
          have := rootArgs_rel cfg (eff.rootKinds (s₁.errnoArg args)) s₁.acts s₁.nextAct 0
            (args.zip (ps ++ List.replicate args.length ({} : ParamAttrs)))
          rwa [hfst] at this
      · exact ST.pure _ fun s h => ⟨ListRel.refl (fun _ => SameTy.refl _) _, h ▸ hs₀⟩
    · exact ST.pure _ fun s h => ⟨ListRel.refl (fun _ => SameTy.refl _) _, h ▸ hs₀⟩
  · exact ST.pure _ fun s h => ⟨ListRel.refl (fun _ => SameTy.refl _) _, h⟩

theorem ST.checkAttrs_ty {w : String} {a : ParamAttrs} {v : Val} {t : Ty}
    (ha : a.derefOnPtr t = true) (hv : v.hasTy t = true) :
    ST P (IR.checkAttrs w a v) (fun v' s => v'.hasTy t = true ∧ P s) :=
  (ST.checkAttrs ha hv).post fun _ _ ⟨h, hs⟩ => ⟨h t hv, hs⟩

end LLVM2Lean.IR.Sound
