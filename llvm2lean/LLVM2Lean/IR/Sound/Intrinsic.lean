import LLVM2Lean.IR.Sound.Const

/-!
# Intrinsics (docs: intrinsic functions, "How an intrinsic is recognised"): `IntrinsicOk`

On arguments of the parameter types of a checked signature (`Intrinsic.sigOk`), with literal
immediate arguments, every intrinsic raises no `illFormed` and returns a value of its return type.
-/

namespace LLVM2Lean.IR.Sound

open LLVM2Lean FVM LLVM2Lean.IR
variable {w : Who}

variable {m : Module} {n : Nat} {P : St → Prop}

/-- An integer-like or floating-point-like type: a scalar of width `w` (one lane) or a vector of
`k` lanes of width `w`. -/
inductive LaneTy : Ty → Nat → Bool → Nat → Prop where
  | int (w : Nat) : LaneTy (.int w) w false 1
  | fp (f : FTy) : LaneTy (.fp f) f.width false 1
  | vint (k w : Nat) : LaneTy (.vec k (.int w)) w true k
  | vfp (k : Nat) (f : FTy) : LaneTy (.vec k (.fp f)) f.width true k

theorem laneTy_of {t : Ty} (h : t.isIntLike = true ∨ t.isFpLike = true) :
    ∃ w b k, LaneTy t w b k := by
  cases t with
  | int w => exact ⟨_, _, _, .int w⟩
  | fp f => exact ⟨_, _, _, .fp f⟩
  | vec k e =>
    cases e with
    | int w => exact ⟨_, _, _, .vint k w⟩
    | fp f => exact ⟨_, _, _, .vfp k f⟩
    | _ => simp [Ty.isIntLike, Ty.isFpLike, Ty.sized, Ty.isScalar, Ty.scalarOf] at h
  | _ => simp [Ty.isIntLike, Ty.isFpLike, Ty.sized, Ty.scalarOf] at h

/-- The lanes of a value of a lane type. -/
theorem LaneTy.lanes {t : Ty} {w k : Nat} {b : Bool} (ht : LaneTy t w b k) {v : Val}
    (hv : v.hasTy t = true) :
    ∃ xs : List (PVal w), intLanes t v = pure ⟨w, xs, b⟩ ∧ xs.length = k ∧
      (if b then v.asIntLanes w else (do pure [← v.asInt w] : M (List (PVal w)))) = pure xs := by
  cases ht with
  | int w =>
    obtain ⟨x, rfl⟩ := Typing.int_iff.mp hv
    exact ⟨[x], by simp [intLanes], rfl, by simp⟩
  | fp f =>
    obtain ⟨x, rfl⟩ := Typing.fp_iff.mp hv
    exact ⟨[x], by simp [intLanes], rfl, by simp⟩
  | vint k w =>
    obtain ⟨vs, rfl, hl, hvs⟩ := Typing.vec_iff.mp hv
    obtain ⟨xs, hxs, hlx⟩ := asIntLanes_eq hvs
    exact ⟨xs, by simp [intLanes, hxs], by omega, by simpa using hxs⟩
  | vfp k f =>
    obtain ⟨vs, rfl, hl, hvs⟩ := Typing.vec_iff.mp hv
    obtain ⟨xs, hxs, hlx⟩ := asIntLanes_eq (w := f.width) fun x hx => by
      obtain ⟨y, rfl⟩ := Typing.fp_iff.mp (hvs x hx); simp [Val.hasTy]
    exact ⟨xs, by simp [intLanes, hxs], by omega, by simpa using hxs⟩

/-- Lanes of the right count rebuild a value of the lane type. -/
theorem LaneTy.ofLanes {t : Ty} {w k : Nat} {b : Bool} (ht : LaneTy t w b k) (xs : List (PVal w))
    (hl : xs.length = k) : ∃ r, IR.ofLanes w b xs = pure r ∧ r.hasTy t = true := by
  cases ht with
  | int w | fp f =>
    match xs, hl with
    | [x], _ => exact ⟨_, rfl, by simp [Val.hasTy]⟩
  | vint k w =>
    refine ⟨_, rfl, ?_⟩
    have := ofLanes_hasTy xs; rwa [hl] at this
  | vfp k f =>
    refine ⟨_, rfl, ?_⟩
    simp only [Val.ofLanes, Val.hasTy, List.length_map, hl, BEq.rfl, Bool.true_and]
    exact Typing.allHaveTy_iff.mpr fun x hx => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx; simp [Val.hasTy]

theorem ST.lanes1 {t : Ty} (ht : t.isIntLike = true ∨ t.isFpLike = true)
    (f : {w : Nat} → PVal w → PVal w) {a : Val} (ha : a.hasTy t = true) :
    ST P (IR.lanes1 t f a) (fun v s => v.hasTy t = true ∧ P s) := by
  obtain ⟨w, b, k, hlt⟩ := laneTy_of ht
  obtain ⟨xs, hxs, hl, -⟩ := hlt.lanes ha
  obtain ⟨r, hr, hrt⟩ := hlt.ofLanes (xs.map f) (by simp [hl])
  unfold IR.lanes1
  rw [hxs, pure_bind]
  dsimp only
  rw [hr]
  exact ST.pure _ fun _ h => ⟨hrt, h⟩

theorem ST.lanes2 {t : Ty} (ht : t.isIntLike = true ∨ t.isFpLike = true)
    (f : {w : Nat} → PVal w → PVal w → PVal w) {a b : Val} (ha : a.hasTy t = true)
    (hb : b.hasTy t = true) :
    ST P (IR.lanes2 t f a b) (fun v s => v.hasTy t = true ∧ P s) := by
  obtain ⟨w, bv, k, hlt⟩ := laneTy_of ht
  cases hlt with
  | int w =>
    obtain ⟨x, rfl⟩ := Typing.int_iff.mp ha
    obtain ⟨y, rfl⟩ := Typing.int_iff.mp hb
    simp only [IR.lanes2, intLanes, Val.asInt_int, pure_bind]
    exact ST.pure _ fun _ h => ⟨by simp [Val.hasTy], h⟩
  | fp f' =>
    obtain ⟨x, rfl⟩ := Typing.fp_iff.mp ha
    obtain ⟨y, rfl⟩ := Typing.fp_iff.mp hb
    simp only [IR.lanes2, intLanes, Val.asInt_int, pure_bind]
    exact ST.pure _ fun _ h => ⟨by simp [Val.hasTy], h⟩
  | vint k w =>
    obtain ⟨as, rfl, hla, has⟩ := Typing.vec_iff.mp ha
    obtain ⟨bs, rfl, hlb, hbs⟩ := Typing.vec_iff.mp hb
    obtain ⟨xs, hxs, hlx⟩ := asIntLanes_eq has
    obtain ⟨ys, hys, hly⟩ := asIntLanes_eq hbs
    simp only [IR.lanes2, intLanes, hxs, hys, pure_bind, ↓reduceIte,
      show xs.length = ys.length by omega]
    refine ST.pure _ fun _ h => ⟨?_, h⟩
    have := ofLanes_hasTy (List.zipWith f xs ys)
    simpa [hlx, hly, hla, hlb] using this
  | vfp k f' =>
    obtain ⟨as, rfl, hla, has⟩ := Typing.vec_iff.mp ha
    obtain ⟨bs, rfl, hlb, hbs⟩ := Typing.vec_iff.mp hb
    have hint : ∀ {vs : List Val}, (∀ x ∈ vs, x.hasTy (.fp f') = true) →
        ∀ x ∈ vs, x.hasTy (.int f'.width) = true := fun h x hx => by
      obtain ⟨y, rfl⟩ := Typing.fp_iff.mp (h x hx); simp [Val.hasTy]
    obtain ⟨xs, hxs, hlx⟩ := asIntLanes_eq (hint has)
    obtain ⟨ys, hys, hly⟩ := asIntLanes_eq (hint hbs)
    simp only [IR.lanes2, intLanes, hxs, hys, pure_bind, ↓reduceIte,
      show xs.length = ys.length by omega]
    refine ST.pure _ fun _ h => ⟨?_, h⟩
    simp only [Val.ofLanes, Val.hasTy, List.length_map, List.length_zipWith, hlx, hly, hla, hlb,
      Nat.min_self, BEq.rfl, Bool.true_and]
    exact Typing.allHaveTy_iff.mpr fun x hx => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx; simp [Val.hasTy]

theorem ST.lanes3 {t : Ty} (ht : t.isIntLike = true ∨ t.isFpLike = true)
    (f : {w : Nat} → PVal w → PVal w → PVal w → PVal w) {a b c : Val} (ha : a.hasTy t = true)
    (hb : b.hasTy t = true) (hc : c.hasTy t = true) :
    ST P (IR.lanes3 t f a b c) (fun v s => v.hasTy t = true ∧ P s) := by
  obtain ⟨w, bv, k, hlt⟩ := laneTy_of ht
  cases hlt with
  | int w =>
    obtain ⟨x, rfl⟩ := Typing.int_iff.mp ha
    obtain ⟨y, rfl⟩ := Typing.int_iff.mp hb
    obtain ⟨z, rfl⟩ := Typing.int_iff.mp hc
    simp only [IR.lanes3, intLanes, Val.asInt_int, pure_bind]
    exact ST.pure _ fun _ h => ⟨by simp [Val.hasTy], h⟩
  | fp f' =>
    obtain ⟨x, rfl⟩ := Typing.fp_iff.mp ha
    obtain ⟨y, rfl⟩ := Typing.fp_iff.mp hb
    obtain ⟨z, rfl⟩ := Typing.fp_iff.mp hc
    simp only [IR.lanes3, intLanes, Val.asInt_int, pure_bind]
    exact ST.pure _ fun _ h => ⟨by simp [Val.hasTy], h⟩
  | vint k w =>
    obtain ⟨as, rfl, hla, has⟩ := Typing.vec_iff.mp ha
    obtain ⟨bs, rfl, hlb, hbs⟩ := Typing.vec_iff.mp hb
    obtain ⟨cs, rfl, hlc, hcs⟩ := Typing.vec_iff.mp hc
    obtain ⟨xs, hxs, hlx⟩ := asIntLanes_eq has
    obtain ⟨ys, hys, hly⟩ := asIntLanes_eq hbs
    obtain ⟨zs, hzs, hlz⟩ := asIntLanes_eq hcs
    simp only [IR.lanes3, intLanes, hxs, hys, hzs, pure_bind, ↓reduceIte,
      show xs.length = ys.length ∧ ys.length = zs.length from ⟨by omega, by omega⟩,
      and_self]
    refine ST.pure _ fun _ h => ⟨?_, h⟩
    have := ofLanes_hasTy (List.zipWith (fun x (y, z) => f x y z) xs (ys.zip zs))
    simpa [hlx, hly, hlz, hla, hlb, hlc] using this
  | vfp k f' =>
    obtain ⟨as, rfl, hla, has⟩ := Typing.vec_iff.mp ha
    obtain ⟨bs, rfl, hlb, hbs⟩ := Typing.vec_iff.mp hb
    obtain ⟨cs, rfl, hlc, hcs⟩ := Typing.vec_iff.mp hc
    have hint : ∀ {vs : List Val}, (∀ x ∈ vs, x.hasTy (.fp f') = true) →
        ∀ x ∈ vs, x.hasTy (.int f'.width) = true := fun h x hx => by
      obtain ⟨y, rfl⟩ := Typing.fp_iff.mp (h x hx); simp [Val.hasTy]
    obtain ⟨xs, hxs, hlx⟩ := asIntLanes_eq (hint has)
    obtain ⟨ys, hys, hly⟩ := asIntLanes_eq (hint hbs)
    obtain ⟨zs, hzs, hlz⟩ := asIntLanes_eq (hint hcs)
    simp only [IR.lanes3, intLanes, hxs, hys, hzs, pure_bind, ↓reduceIte,
      show xs.length = ys.length ∧ ys.length = zs.length from ⟨by omega, by omega⟩,
      and_self]
    refine ST.pure _ fun _ h => ⟨?_, h⟩
    simp only [Val.ofLanes, Val.hasTy, List.length_map, List.length_zipWith, List.length_zip,
      hlx, hly, hlz, hla, hlb, hlc, Nat.min_self, BEq.rfl, Bool.true_and]
    exact Typing.allHaveTy_iff.mpr fun x hx => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx; simp [Val.hasTy]

/-! ## Small pieces -/

theorem ST.immBool {v : Val} (hv : ∃ w x, v = .int w (.val x)) (h1 : v.hasTy (.int 1) = true) :
    ST P (IR.immBool v) (fun _ s => P s) := by
  obtain ⟨w, x, rfl⟩ := hv
  obtain ⟨y, hy⟩ := Typing.int_iff.mp h1
  simp only [Val.int.injEq] at hy
  obtain ⟨rfl, hxy⟩ := hy
  cases hxy
  simp only [IR.immBool, Val.asInt_int, pure_bind]
  exact ST.pure _ fun _ h => h

theorem ST.memLen {w : Nat} {v : Val} (hv : v.hasTy (.int w) = true) :
    ST P (IR.memLen w v) (fun _ s => P s) := by
  obtain ⟨x, rfl⟩ := Typing.int_iff.mp hv
  simp only [IR.memLen, Val.asInt_int, pure_bind]
  exact (ST.getDefined _ x).bind fun _ => ST.pure _ fun _ h => h

theorem ST.assumeAlignExec {aw ow : Nat} {p a o : Val} (hp : p.hasTy .ptr = true)
    (ha : a.hasTy (.int aw) = true) (ho : o.hasTy (.int ow) = true) :
    ST P (IR.assumeAlignExec aw ow p a o) (fun _ s => P s) := by
  obtain ⟨q, rfl⟩ := Typing.ptr_iff.mp hp
  obtain ⟨x, rfl⟩ := Typing.int_iff.mp ha
  obtain ⟨y, rfl⟩ := Typing.int_iff.mp ho
  unfold IR.assumeAlignExec
  simp only [Val.asPtr_ptr, Val.asInt_int, pure_bind]
  refine (ST.fixedR _).bind fun _ => ?_
  split
  · exact ST.ub _
  · exact ST.pure _ fun _ h => h

theorem ST.typeidFor {v : Val} (hv : v.hasTy .ptr = true) :
    ST P (Eh.typeidFor v) (fun r s => r.hasTy (.int 32) = true ∧ P s) := by
  obtain ⟨q, rfl⟩ := Typing.ptr_iff.mp hv
  unfold Eh.typeidFor
  simp only [Val.asPtr_ptr, pure_bind]
  split
  · refine ST.getAddrs.bind fun _ => ?_
    split
    · exact ST.pure _ fun _ h => ⟨rfl, h.2⟩
    · exact ST.ub _
  · exact ST.ub _

/-! ## Argument lists of known types -/

theorem args_zero {args : List Val} (h : Val.haveTys args [] = true) : args = [] := by
  cases args <;> simp_all [Val.haveTys]

theorem args_one {args : List Val} {t : Ty} (h : Val.haveTys args [t] = true) :
    ∃ a, args = [a] ∧ a.hasTy t = true := by
  match args, h with
  | [a], h => simp only [Val.haveTys, Bool.and_true] at h; exact ⟨a, rfl, h⟩
  | [], h | _ :: _ :: _, h => simp [Val.haveTys] at h

theorem args_two {args : List Val} {t u : Ty} (h : Val.haveTys args [t, u] = true) :
    ∃ a b, args = [a, b] ∧ a.hasTy t = true ∧ b.hasTy u = true := by
  match args, h with
  | [a, b], h => simp only [Val.haveTys, Bool.and_true, Bool.and_eq_true] at h; exact ⟨a, b, rfl, h⟩
  | [], h | [_], h | _ :: _ :: _ :: _, h => simp [Val.haveTys] at h

theorem args_three {args : List Val} {t u v : Ty} (h : Val.haveTys args [t, u, v] = true) :
    ∃ a b c, args = [a, b, c] ∧ a.hasTy t = true ∧ b.hasTy u = true ∧ c.hasTy v = true := by
  match args, h with
  | [a, b, c], h =>
    simp only [Val.haveTys, Bool.and_true, Bool.and_eq_true] at h; exact ⟨a, b, c, rfl, h.1, h.2⟩
  | [], h | [_], h | [_, _], h | _ :: _ :: _ :: _ :: _, h => simp [Val.haveTys] at h

theorem args_four {args : List Val} {t u v x : Ty} (h : Val.haveTys args [t, u, v, x] = true) :
    ∃ a b c d, args = [a, b, c, d] ∧ a.hasTy t = true ∧ b.hasTy u = true ∧ c.hasTy v = true ∧
      d.hasTy x = true := by
  match args, h with
  | [a, b, c, d], h =>
    simp only [Val.haveTys, Bool.and_true, Bool.and_eq_true] at h
    exact ⟨a, b, c, d, rfl, h.1, h.2.1, h.2.2⟩
  | [], h | [_], h | [_, _], h | [_, _, _], h | _ :: _ :: _ :: _ :: _ :: _, h =>
    simp [Val.haveTys] at h

/-! ## The intrinsics -/

theorem NoIll.discard {α : Type} {x : Except Outcome α} (h : NoIll x) :
    NoIll (Functor.discard x) := by
  constructor; intro e he
  cases hx : x with
  | ok a => rw [hx] at he; cases he
  | error e' => rw [hx] at he; cases he; exact h.out _ hx

theorem ST.memRead_noIll {α : Type} {f : Mem → Except Outcome α} (hf : ∀ mm, NoIll (f mm)) :
    ST P (IR.memRead f) (fun _ s => P s) :=
  ST.memRead fun s hs => by
    cases h : f s.mem with
    | ok _ => exact hs
    | error e => exact (hf s.mem).out e h

/-- The bulk-limit check of a memory intrinsic: accesses only, so UB or nothing. -/
theorem bulkCheck_noIll (mm : Mem) (s d : PPtr) (len : Nat) :
    NoIll (do
      let x ← Mem.deref s
      Functor.discard (mm.check x len 1 .read)
      let y ← Mem.deref d
      Functor.discard (mm.check y len 1 .write) : Except Outcome Unit) :=
  NoIll.bind (Mem.deref_noIll _) fun _ _ => NoIll.bind (NoIll.discard (Mem.check_noIll _ _ _ _))
    fun _ _ => NoIll.bind (Mem.deref_noIll _) fun _ _ => NoIll.discard (Mem.check_noIll _ _ _ _)

theorem bulkCheck1_noIll (mm : Mem) (d : PPtr) (len : Nat) :
    NoIll (do
      let y ← Mem.deref d
      Functor.discard (mm.check y len 1 .write) : Except Outcome Unit) :=
  NoIll.bind (Mem.deref_noIll _) fun _ _ => NoIll.discard (Mem.check_noIll _ _ _ _)

/-- The literal immediate arguments, at the position of the second argument. -/
theorem imm_second {i : Intrinsic} {args : List Val} {a b : Val} (hargs : args = [a, b])
    (hi : 1 ∈ i.immArgs) (himm : ∀ k ∈ i.immArgs, ∀ v, args[k]? = some v → ∃ w x, v = .int w (.val x)) :
    ∃ w x, b = .int w (.val x) := himm 1 hi b (by rw [hargs]; rfl)

/-- `memcpy.inline`'s ranges test (`checkInlineRanges`): UB or nothing. -/
theorem ST.checkInlineRanges {m : Module} {n : Nat} (i : Intrinsic) (d s : PPtr) (len : Nat) :
    ST (Inv m n) (IR.checkInlineRanges i d s len) (fun _ s => Inv m n s) := by
  unfold IR.checkInlineRanges
  split
  · refine (ST.fixedOf _).bind fun _ => (ST.fixedOf _).bind fun _ => ?_
    split
    · split
      · exact ST.ub _
      · exact ST.pure _ fun _ h => h
    · exact ST.pure _ fun _ h => h
  · exact ST.pure _ fun _ h => h

/-- `llvm.memcpy`'s overlap check before a refusal (`copyOverlapUB`): UB or nothing. -/
theorem ST.copyOverlapUB {m : Module} {n : Nat} (d s : PPtr) (len : Nat) :
    ST (Inv m n) (IR.copyOverlapUB d s len) (fun _ s => Inv m n s) := by
  unfold IR.copyOverlapUB
  split
  · refine (ST.fixedOf _).bind fun _ => (ST.fixedOf _).bind fun _ => ?_
    split
    · split
      · exact ST.ub _
      · exact ST.pure _ fun _ h => h
    · exact ST.pure _ fun _ h => h
  · exact ST.pure _ fun _ h => h

/-- A volatile memory intrinsic's prelude (`volatileBulk`): an event, `unsupported`, or the
decided UB of the operation before it, the state kept. -/
theorem ST.volatileBulk {m : Module} {n : Nat} (vol : Bool) (i : Intrinsic) (d : PPtr)
    (s : Option PPtr) (len : Nat) :
    ST (Inv m n) (IR.volatileBulk vol i d s len) (fun _ s => Inv m n s) := by
  unfold IR.volatileBulk
  split
  · exact ST.pure _ fun _ h => h
  split
  · exact ST.emit _
  refine ST.ite_vol (fun _ => ST.ub _) (fun _ => ?_)
  refine (ST.get.post fun _ _ h => h.2).bind fun _ => ?_
  dsimp only
  refine ST.bind (R := fun _ s => Inv m n s) ?_ fun _ => ?_
  · refine ST.ite_vol (fun _ => ?_) (fun _ => ST.pure _ fun _ h => h)
    refine ST.bind (R := fun _ s => Inv m n s) ?_ fun _ => ?_
    · exact ST.ite_vol (fun _ => ST.ite_vol (fun _ => ST.ub _) (fun _ => ST.pure _ fun _ h => h))
        (fun _ => ST.map (Q := fun _ s => Inv m n s) (ST.checkAtomicWrite _ _))
    · split
      · exact ST.map (Q := fun _ s => Inv m n s) (ST.checkR _ _ _ _)
      · exact ST.pure _ fun _ h => h
  refine ST.bind (R := fun _ s => Inv m n s) ?_ fun _ => ?_
  · repeat' (first
      | exact ST.pure _ fun _ h => h
      | exact ST.map (Q := fun _ s => Inv m n s) (ST.checkRead _ _)
      | refine (ST.map (Q := fun _ s => Inv m n s) (ST.checkR _ _ _ _)).bind fun _ => ?_
      | split)
  refine ST.ite_vol (fun _ => ST.emit _) (fun _ => ?_)
  refine ST.bind (R := fun _ s => Inv m n s) ?_ fun _ => ?_
  · split
    · exact ST.ite_vol (fun _ => ST.copyOverlapUB _ _ _) (fun _ => ST.pure _ fun _ h => h)
    · exact ST.pure _ fun _ h => h
  split
  · exact ST.unsupported _
  · exact ST.unsupported _

/-- A volatile memory intrinsic's environment answer (`volatileAfter`): nothing, a draw, or a
trap after it; the state kept, but for the answer's tick. -/
theorem ST.volatileAfter {m : Module} {n : Nat} (vol : Bool) :
    ST (Inv m n) (IR.volatileAfter vol) (fun _ s => Inv m n s) := by
  unfold IR.volatileAfter
  refine ST.ite_vol (fun _ => ?_) (fun _ => ST.pure _ fun _ h => h)
  exact (ST.chooseEnv.post fun _ s ⟨s₀, h, hs⟩ => hs ▸ h.bump _).bind fun _ =>
    ST.ite_vol (fun _ => ST.throw (e := .trap) trivial) (fun _ => ST.pure _ fun _ h => h)

theorem _root_.LLVM2Lean.IR.Intrinsic.exec_fma (a b c : Val) (fty : FnTy)
    (cfg : SemCfg) : Intrinsic.exec .fma [a, b, c] fty cfg = fmaVal cfg.fp fty.ret a b c := by
  simp only [Intrinsic.exec]

theorem _root_.LLVM2Lean.IR.Intrinsic.exec_fmuladd (a b c : Val) (fty : FnTy)
    (cfg : SemCfg) :
    Intrinsic.exec .fmuladd [a, b, c] fty cfg = fmuladdVal cfg.fp fty.ret a b c := by
  simp only [Intrinsic.exec]

/-- `llvm.sqrt` and the round-to-integral intrinsics: bits of the format, or `unsupported` on a
vector. -/
theorem ST.exec_fUnary {i : Intrinsic} (hi : i = .sqrt ∨ ∃ d, i = .fround d) {fty : FnTy}
    (cfg : SemCfg) (ht : fty.ret.isFpLike = true) {a : Val}
    (ha : a.hasTy fty.ret = true) :
    ST (Inv m n) (Intrinsic.exec i [a] fty cfg)
      (fun v s => v.hasTy fty.ret = true ∧ Inv m n s) := by
  obtain ⟨ps, t, va⟩ := fty
  dsimp only at ht ha ⊢
  cases t with
  | fp f =>
    obtain ⟨x, rfl⟩ := Typing.fp_iff.mp ha
    rcases hi with rfl | ⟨d, rfl⟩ <;>
      (simp only [Intrinsic.exec]; (try dsimp only)
       split <;> first | exact ST.unsupported_bind _ | fp_rest)
  | vec k e =>
    rcases hi with rfl | ⟨d, rfl⟩ <;> (simp only [Intrinsic.exec]; exact ST.unsupported _)
  | _ => simp [Ty.isFpLike, Ty.sized, Ty.scalarOf] at ht

/-- The minimum and maximum intrinsics: bits of the format, or `unsupported` on a vector. -/
theorem ST.exec_fMinMax (k : FMinMax) {fty : FnTy} (cfg : SemCfg)
    (ht : fty.ret.isFpLike = true) {a b : Val} (ha : a.hasTy fty.ret = true)
    (hb : b.hasTy fty.ret = true) :
    ST (Inv m n) (Intrinsic.exec (.fminmax k) [a, b] fty cfg)
      (fun v s => v.hasTy fty.ret = true ∧ Inv m n s) := by
  obtain ⟨ps, t, va⟩ := fty
  dsimp only at ht ha hb ⊢
  cases t with
  | fp f =>
    obtain ⟨x, rfl⟩ := Typing.fp_iff.mp ha
    obtain ⟨y, rfl⟩ := Typing.fp_iff.mp hb
    simp only [Intrinsic.exec]; (try dsimp only)
    split <;> first
      | exact ST.unsupported_bind _
      | (simp only [Val.asInt_int, pure_bind]
         repeat' (first | exact ST.unsupported _ | fp_ret | split))
  | vec kk e => simp only [Intrinsic.exec]; exact ST.unsupported _
  | _ => simp [Ty.isFpLike, Ty.sized, Ty.scalarOf] at ht

/-- `llvm.ucmp`/`llvm.scmp` on operands of an integer-like type `pt`: a value of the integer-like
result type of the same lane count. -/
theorem ST.exec_cmp3 {i : Intrinsic} (hi : i = .ucmp ∨ i = .scmp) {fty : FnTy}
    (cfg : SemCfg) {pt : Ty} (hp : fty.params = [pt, pt])
    (hpi : pt.isIntLike = true) (hri : fty.ret.isIntLike = true)
    (hbl : fty.ret.boolLike = pt.boolLike) {a b : Val} (ha : a.hasTy pt = true)
    (hb : b.hasTy pt = true) :
    ST P (Intrinsic.exec i [a, b] fty cfg) (fun v s => v.hasTy fty.ret = true ∧ P s) := by
  obtain ⟨ps, rt, va⟩ := fty
  dsimp only at hp hri hbl ⊢
  subst hp
  rcases hi with rfl | rfl
  all_goals
    cases pt with
    | int w =>
      cases rt with
      | int rw =>
        obtain ⟨x, rfl⟩ := Typing.int_iff.mp ha
        obtain ⟨y, rfl⟩ := Typing.int_iff.mp hb
        simp only [Intrinsic.exec, Val.asInt_int, pure_bind]
        exact ST.pure _ fun _ h => ⟨by simp [Val.hasTy], h⟩
      | vec k e => simp [Ty.boolLike] at hbl
      | _ => simp [Ty.isIntLike, Ty.sized, Ty.scalarOf] at hri
    | vec k e =>
      cases e with
      | int w =>
        cases rt with
        | vec k' e' =>
          cases e' with
          | int rw =>
            have hk : k' = k := by simpa [Ty.boolLike] using hbl
            obtain ⟨as, rfl, hla, has⟩ := Typing.vec_iff.mp ha
            obtain ⟨bs, rfl, hlb, hbs⟩ := Typing.vec_iff.mp hb
            obtain ⟨xs, hxs, hlx⟩ := asIntLanes_eq has
            obtain ⟨ys, hys, hly⟩ := asIntLanes_eq hbs
            simp only [Intrinsic.exec, hxs, hys, pure_bind, ↓reduceIte,
              show xs.length = ys.length by omega]
            refine ST.pure _ fun _ h => ⟨?_, h⟩
            have hg : ∀ (g : PVal w → PVal w → PVal rw),
                (Val.ofLanes rw (List.zipWith g xs ys)).hasTy (.vec k' (.int rw)) = true :=
              fun g => by
                have := ofLanes_hasTy (List.zipWith g xs ys)
                simpa [hlx, hly, hla, hlb, hk] using this
            exact hg _
          | _ => simp [Ty.isIntLike, Ty.sized, Ty.isScalar, Ty.scalarOf] at hri
        | int rw => simp [Ty.boolLike] at hbl
        | _ => simp [Ty.isIntLike, Ty.sized, Ty.scalarOf] at hri
      | _ => simp [Ty.isIntLike, Ty.sized, Ty.isScalar, Ty.scalarOf] at hpi
    | _ => simp [Ty.isIntLike, Ty.sized, Ty.scalarOf] at hpi

/-! ### The variable argument intrinsics (`Sem/VaList.lean`) -/

/-- A store of a byte image, of the image's own width, raises no `illFormed`. -/
theorem admits_byteImage (bs : List Byte) : Ty.admits (.byte (8 * bs.length)) (.byte bs) = true := by
  simp only [Ty.admits, beq_iff_eq]; omega

theorem admits_int192 (x : BitVec 192) : Ty.admits (.int 192) (.int 192 (.val x)) = true := by
  simp [Ty.admits]

/-- `llvm.va_end`'s store: 24 unspecified bytes at `b192`. -/
theorem admits_vaEndBytes : Ty.admits (.byte 192) (.byte vaEndBytes) = true := rfl

theorem admits_vaTag (r : VaRec) : Ty.admits vaTagTy r.tag = true := by
  simp [vaTagTy, VaRec.tag, Ty.admits, Ty.admitsFields]

/-- A store through `storeVia` (`.store` at `Mem`), its value admitted: the frames kept. -/
theorem ST.storeViaA {k : Nat} {sp : AccSpace} {t : Ty} {p : PPtr} {v : Val} {a : Nat}
    (hv : t.admits v = true) :
    ST (Inv m k) (IR.memWrite fun x => x.storeVia sp t p v a) (fun _ s => Inv m k s) :=
  ST.memWrite_inv (fun _ _ => Mem.storeVia_noIll hv _ _ _) fun s mm hs h => by
    rw [Mem.store_frames (Mem.storeVia_ok h), hs.frames]

/-- The areas (`vaBuild`): two `alloca`s in the running frame, the record. -/
theorem ST.vaBuild {k : Nat} (pr : VaPrep) :
    ST (Inv m (k + 1)) (IR.vaBuild pr : M VaRec) (fun _ s => Inv m (k + 1) s) := by
  unfold IR.vaBuild
  simp only [access_mem, memAccess_alloca]
  have halloca : ∀ (size align : Nat) (c : Nat), ST (Inv m (k + 1))
      (IR.liftMem fun x => x.alloca size align Bool.false c) (fun _ s => Inv m (k + 1) s) :=
    fun size align c => (ST.liftMem_inv (R := fun _ => True) (k := k + 1)
      (fun s hs => Mem.alloca_noIll (fun h0 => by have := hs.frames; rw [h0] at this; cases this) _ _ _ _)
      fun s q mm hs h => ⟨trivial, by rw [Mem.alloca_frames h, hs.frames]⟩).post fun _ _ h => h.2
  refine (ST.chooseInt.post fun _ s ⟨s₀, h, hs⟩ => hs ▸ h.bump _).bind fun c₁ => ?_
  refine (halloca _ _ _).bind fun save => ?_
  refine (ST.chooseInt.post fun _ s ⟨s₀, h, hs⟩ => hs ▸ h.bump _).bind fun c₂ => ?_
  refine (halloca _ _ _).bind fun over => ?_
  exact (ST.modify fun s hs => ⟨hs.ok.setActs _, hs.frames⟩).bind fun _ =>
    ST.pure _ fun _ h => h

/-- An area's image (`vaFill`): written over its block once the block is checked of the image's
size, so the write (`Mem.initGlobal`) raises no `illFormed`. -/
theorem ST.vaFill {k : Nat} (p : Ptr) (bs : List Byte) :
    ST (Inv m k) (IR.vaFill p bs : M Unit) (fun _ s => Inv m k s) := by
  unfold IR.vaFill
  simp only [access_mem, memAccess_fixedOf, memAccess_initGlobal]
  split
  · exact ST.pure _ fun _ h => h
  · rename_i hne
    have hpos : 0 < bs.length := by cases bs <;> simp_all
    refine (ST.memRead (f := fun mm => .ok (mm.fixedOf p.blk))
      (Q := fun a s => a = s.mem.fixedOf p.blk ∧ Inv m k s) fun s hs => ⟨rfl, hs⟩).bind
      fun a => ?_
    split
    · rename_i fk
      split
      · rename_i hsz
        refine ST.memWrite fun s ⟨ha, hs⟩ => ?_
        cases hig : s.mem.initGlobal p.blk (.byte (8 * bs.length)) (.byte bs) with
        | error e =>
          unfold Mem.fixedOf at ha
          unfold Mem.initGlobal at hig
          cases hk : s.mem.meta? p.blk with
          | none => rw [hk] at ha; cases ha
          | some km =>
            rw [hk] at ha
            simp only [Option.map_some, Option.some.injEq] at ha
            subst ha
            have hst : (Ty.byte (8 * bs.length)).storable = true := by
              simp only [Ty.storable, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]; omega
            have hss : (Ty.byte (8 * bs.length)).storeSize ≤ km.size := by
              have : km.fixed.size = km.size := rfl
              rw [Ty.storeSize_byte]; omega
            simp only [hst, ↓reduceIte, hk, admits_byteImage, hss, and_self] at hig
            cases hig
        | ok mm =>
          have hfr : mm.frames = s.mem.frames := by
            unfold Mem.initGlobal at hig
            repeat' (first | split at hig | (cases hig; rfl) | cases hig)
          exact ⟨hs.ok.setMem mm, by show mm.frames.length = k; rw [hfr]; exact hs.frames⟩
      · exact ST.unsupported _
    · exact ST.unsupported _

/-- The activation's areas (`vaAreas`). -/
theorem ST.vaAreas {k : Nat} :
    ST (Inv m (k + 1)) (IR.vaAreas : M (VaRec × Option VaPrep)) (fun _ s => Inv m (k + 1) s) := by
  unfold IR.vaAreas
  refine ST.get.bind fun s₁ => ?_
  refine ST.intro fun s₀ ⟨h₁, hs₀⟩ => ?_
  subst h₁
  split
  · exact ST.pure _ fun _ h => h ▸ hs₀
  · split
    · exact ST.unsupported _
    · split
      · exact ST.unsupported _
      · exact ((ST.vaBuild _).pre fun _ h => h ▸ hs₀).bind fun _ => ST.pure _ fun _ h => h
  · exact ST.unsupported _

theorem ST.vaStartExec {k : Nat} {p : Val} (hp : p.hasTy .ptr = true) :
    ST (Inv m (k + 1)) (IR.vaStartExec p : M Unit) (fun _ s => Inv m (k + 1) s) := by
  obtain ⟨q, rfl⟩ := Typing.ptr_iff.mp hp
  unfold IR.vaStartExec
  simp only [Val.asPtr_ptr, pure_bind, access_mem, memAccess_store]
  split
  · refine (ST.get.post fun _ _ h => h.2).bind fun s₁ => ?_
    repeat' (first
      | with_reducible exact ST.ub_bind _
      | with_reducible exact ST.ub _
      | with_reducible exact ST.pure _ fun _ h => h
      | with_reducible refine (ST.checkEffect_discard _ _ _).bind fun _ => ?_
      | with_reducible refine (ST.checkR _ _ _ _).bind fun _ => ?_
      | with_reducible refine ST.vaAreas.bind fun ra => (ST.storeViaA (admits_vaTag ra.1)).bind fun _ => ?_
      | with_reducible refine (ST.vaFill _ _).bind fun _ => ?_
      | exact ST.modify fun s hs => ⟨hs.ok.setActs _, hs.frames⟩
      | split)
  · exact ST.ub _

theorem ST.vaEndExec {k : Nat} {p : Val} (hp : p.hasTy .ptr = true) :
    ST (Inv m (k + 1)) (IR.vaEndExec p : M Unit) (fun _ s => Inv m (k + 1) s) := by
  obtain ⟨q, rfl⟩ := Typing.ptr_iff.mp hp
  unfold IR.vaEndExec
  simp only [Val.asPtr_ptr, pure_bind, access_mem, memAccess_store]
  split
  · refine (ST.get.post fun _ _ h => h.2).bind fun s₁ => ?_
    repeat' (first
      | with_reducible exact ST.ub_bind _
      | with_reducible exact ST.ub _
      | with_reducible refine (ST.checkEffect_discard _ _ _).bind fun _ => ?_
      | with_reducible refine (ST.storeViaA admits_vaEndBytes).bind fun _ => ?_
      | exact ST.modify fun s hs => ⟨hs.ok.setActs _, hs.frames⟩
      | split)
  · exact ST.ub _

/-- The tag's copy (`vaCopyBytes`): `memcpy`'s steps at a length of 24. -/
theorem ST.vaCopyBytes {k : Nat} (d s : PPtr) :
    ST (Inv m k) (IR.vaCopyBytes d s : M Val) (fun _ s => Inv m k s) := by
  unfold IR.vaCopyBytes
  simp only [access_mem, memAccess_copy, memAccess_maskCopied, pure_bind]
  refine (ST.checkRead _ _).bind fun r => (ST.checkEffect_discard _ _ _).bind fun _ => ?_
  obtain ⟨ur, pz⟩ := r
  dsimp only
  refine (ST.memWrite_inv (fun _ _ => Mem.memcpy_noIll _ _ _)
    fun s mm hs h => by rw [Mem.memcpy_frames h, hs.frames]).bind fun _ => ?_
  refine (ST.poisonInits _).bind fun _ => ?_
  split
  · exact ST.pure _ fun _ h => h
  · exact (ST.memWrite_ok fun mm => by rw [maskCopied_frames]).bind fun _ =>
      ST.pure _ fun _ h => h

theorem ST.vaCopyExec {k : Nat} {d s : Val} (hd : d.hasTy .ptr = true) (hs : s.hasTy .ptr = true) :
    ST (Inv m k) (IR.vaCopyExec d s : M Unit) (fun _ s => Inv m k s) := by
  obtain ⟨dq, rfl⟩ := Typing.ptr_iff.mp hd
  obtain ⟨sq, rfl⟩ := Typing.ptr_iff.mp hs
  unfold IR.vaCopyExec
  simp only [Val.asPtr_ptr, pure_bind]
  split
  · refine (ST.get.post fun _ _ h => h.2).bind fun s₁ => ?_
    repeat' (first
      | with_reducible exact ST.unsupported_bind _
      | with_reducible exact ST.ub_bind _
      | refine (ST.map (Q := fun _ s => Inv m k s) (ST.vaCopyBytes _ _)).bind fun _ => ?_
      | refine (ST.get.post fun _ _ h => h.2).bind fun _ => ?_
      | exact ST.modify fun s hs => ⟨hs.ok.setActs _, hs.frames⟩
      | split)
  · exact ST.ub _

/-! ### IR/Sem/Sys/Raw.lean: the raw entry -/

/-! #### The pointers of a call of the kernel's table

A copy of the raw entry reads its pointer with `Val.asPtr`, `illFormed` on a value that is not a
pointer. The pointers a section copies at, and those of the phase it goes on with, are its phase's
own (`callPtrs`), which the decoding makes with `Sys.rawPointer`: values `.ptr`. -/

section
variable {X Pt : Type}

/-- The pointers of an operation on a description: its buffer. -/
def dcPtrs : OS.Linux.DescriptorCall Pt → List Pt
  | .read b _ | .write b _ | .fstat b => [b]
  | .lseek .. => []

/-- The pointers of a phase of a call on a descriptor: its operation's. -/
def phasePtrs : OS.Linux.Descriptor.Phase (OS.Linux.DescriptorCall Pt) → List Pt
  | .lookup _ op | .recheck _ _ op | .position _ _ op | .operate _ _ _ op
  | .releaseStale _ _ op => dcPtrs op
  | .put .. | .release .. => []

/-- **The pointers of a phase** of the kernel's table: the buffers it names. -/
def callPtrs : OS.Linux.Call Pt → List Pt
  | .descriptor c => phasePtrs c
  | .emptyPath _ p b => [p, b]
  | .clock_gettime _ b | .getrandom b _ _ => [b]
  | .close _ | .getpid | .getppid | .gettid | .exit _ | .exit_group _ => []

/-- The phase after a lookup keeps the operation. -/
theorem phasePtrs_found (ops : OS.Linux.Descriptor.Operation X Pt (OS.Linux.DescriptorCall Pt))
    (s : OS.State X) (d : Nat) (cl : Bool) (op : OS.Linux.DescriptorCall Pt) :
    phasePtrs (OS.Linux.Descriptor.found ops s d cl op) = dcPtrs op := by
  unfold OS.Linux.Descriptor.found; split <;> (try split) <;> rfl

/-- An operation on a description copies at its buffer. -/
theorem body_copies (op : OS.Linux.DescriptorCall Pt) (d : Nat) :
    (∀ (s : OS.State X) vs p k,
      (OS.Linux.DescriptorCall.body op d).copyIn () s vs = some (p, k) → p ∈ dcPtrs op) ∧
    (∀ ans seen (s : OS.State X) p b,
      ((OS.Linux.DescriptorCall.body op d).step () ans seen s).2.copyOut = some (p, b) →
      p ∈ dcPtrs op) := by
  constructor
  · intro s vs p k h
    cases op <;> simp [OS.Linux.DescriptorCall.body, OS.Linux.ReadWrite.read,
      OS.Linux.ReadWrite.write, OS.Linux.Offset.lseek, OS.Linux.Offset.moveTo,
      OS.Linux.Metadata.fstat, dcPtrs] at h ⊢ <;>
      (repeat' split at h) <;> simp_all
  · intro ans seen s p b h
    cases op <;> simp [OS.Linux.DescriptorCall.body, OS.Linux.ReadWrite.read,
      OS.Linux.ReadWrite.write, OS.Linux.Offset.lseek, OS.Linux.Offset.moveTo,
      OS.Linux.Metadata.fstat, dcPtrs] at h ⊢ <;>
      (repeat' split at h) <;> simp_all [OS.give]


/-- **A section of the kernel's table copies at its phase's pointers**, in and out. -/
theorem spec_copies (c : OS.Linux.Call Pt) :
    (∀ (s : OS.State X) vs p k, (OS.Linux.Table.spec (X := X)).copyIn c s vs = some (p, k) →
      p ∈ callPtrs c) ∧
    (∀ ans seen (s : OS.State X) p b,
      ((OS.Linux.Table.spec (X := X)).step c ans seen s).2.copyOut = some (p, b) →
      p ∈ callPtrs c) := by
  constructor
  · intro s vs p k h
    cases c
    case descriptor ph =>
      cases ph <;> simp [OS.Linux.Table.spec, OS.Spec.select, OS.Linux.Table.sectionOf,
        OS.Spec.mapResult, OS.Linux.Descriptor.sectionOf, OS.Linux.Descriptor.lookup,
        OS.Linux.Descriptor.recheck, OS.Linux.Descriptor.position, OS.Linux.Descriptor.operate,
        OS.Linux.Descriptor.put, OS.Linux.Descriptor.release, OS.Linux.DescriptorCall.operation,
        callPtrs, phasePtrs] at h ⊢
      exact (body_copies _ _).1 _ _ _ _ h
    case close cp =>
      cases cp <;> simp [OS.Linux.Table.spec, OS.Spec.select, OS.Linux.Table.sectionOf,
        OS.Spec.mapResult, OS.Linux.Close.sectionOf, OS.Linux.Close.table,
        OS.Linux.Close.flush, OS.Linux.Descriptor.put, OS.Linux.Descriptor.release] at h
    all_goals simp [OS.Linux.Table.spec, OS.Spec.select, OS.Linux.Table.sectionOf,
        OS.Spec.mapResult, OS.Linux.Metadata.emptyPath, OS.Linux.Time.clock_gettime,
        OS.Linux.Random.getrandom, OS.Linux.Process.getpid, OS.Linux.Process.getppid,
        OS.Linux.Process.gettid, OS.Linux.Exit.exit, OS.Linux.Exit.exit_group, callPtrs] at h ⊢ <;>
      (repeat' split at h) <;> simp_all
  · intro ans seen s p b h
    cases c
    case descriptor ph =>
      cases ph <;> simp [OS.Linux.Table.spec, OS.Spec.select, OS.Linux.Table.sectionOf,
        OS.Spec.mapResult, OS.Outcome.mapResult, OS.Linux.Descriptor.sectionOf,
        OS.Linux.Descriptor.lookup, OS.Linux.Descriptor.recheck, OS.Linux.Descriptor.position,
        OS.Linux.Descriptor.operate, OS.Linux.Descriptor.put, OS.Linux.Descriptor.release,
        OS.Linux.DescriptorCall.operation, OS.give, callPtrs, phasePtrs] at h ⊢ <;>
        first
        | exact (body_copies _ _).2 _ _ _ _ _ h
        | ((repeat' split at h) <;> simp_all)
    case close cp =>
      cases cp <;> simp [OS.Linux.Table.spec, OS.Spec.select, OS.Linux.Table.sectionOf,
        OS.Spec.mapResult, OS.Outcome.mapResult, OS.Linux.Close.sectionOf, OS.Linux.Close.table,
        OS.Linux.Close.flush, OS.Linux.Descriptor.put, OS.Linux.Descriptor.release,
        OS.give] at h <;>
        (repeat' split at h) <;> simp_all
    all_goals simp [OS.Linux.Table.spec, OS.Spec.select, OS.Linux.Table.sectionOf,
        OS.Spec.mapResult, OS.Outcome.mapResult, OS.Linux.Metadata.emptyPath,
        OS.Linux.Time.clock_gettime, OS.Linux.Random.getrandom, OS.Linux.Process.getpid,
        OS.Linux.Process.getppid, OS.Linux.Process.gettid, OS.Linux.Exit.exit,
        OS.Linux.Exit.exit_group, OS.give, callPtrs] at h ⊢ <;>
      (repeat' split at h) <;> simp_all

/-- **A section goes on with a phase whose pointers are its phase's.** -/
theorem spec_step (c : OS.Linux.Call Pt) (ans : OS.Answer) (seen : OS.Seen) (s : OS.State X)
    {c' : OS.Linux.Call Pt}
    (h : ((OS.Linux.Table.spec (X := X)).step c ans seen s).2.result = .step c') :
    ∀ p ∈ callPtrs c', p ∈ callPtrs c := by
  intro p hp
  cases c
  case descriptor ph =>
    cases ph <;> simp only [OS.Linux.Table.spec, OS.Spec.select, OS.Linux.Table.sectionOf,
        OS.Spec.mapResult, OS.Outcome.mapResult, OS.Linux.Descriptor.sectionOf,
        OS.Linux.Descriptor.lookup, OS.Linux.Descriptor.recheck, OS.Linux.Descriptor.position,
        OS.Linux.Descriptor.operate, OS.Linux.Descriptor.put, OS.Linux.Descriptor.release,
        OS.Linux.Descriptor.afterOperation, OS.Linux.DescriptorCall.operation, OS.give] at h <;>
      (repeat' split at h)
    all_goals (try simp only [OS.Linux.Next.map] at h)
    all_goals first
      | (cases h; done)
      | (cases h; simp only [callPtrs, phasePtrs_found] at hp ⊢; revert hp; simp [phasePtrs])
  case close cp =>
    cases cp <;> simp only [OS.Linux.Table.spec, OS.Spec.select, OS.Linux.Table.sectionOf,
        OS.Spec.mapResult, OS.Outcome.mapResult, OS.Linux.Close.sectionOf, OS.Linux.Close.table,
        OS.Linux.Close.flush, OS.Linux.Descriptor.put, OS.Linux.Descriptor.release,
        OS.give] at h <;>
      (repeat' split at h)
    all_goals (try simp only [OS.Linux.Next.map] at h)
    all_goals first
      | (cases h; done)
      | (cases h; simp [callPtrs] at hp)
  all_goals simp [OS.Linux.Table.spec, OS.Spec.select, OS.Linux.Table.sectionOf,
        OS.Spec.mapResult, OS.Outcome.mapResult, OS.Linux.Metadata.emptyPath,
        OS.Linux.Time.clock_gettime, OS.Linux.Random.getrandom, OS.Linux.Process.getpid,
        OS.Linux.Process.getppid, OS.Linux.Process.gettid, OS.Linux.Exit.exit,
        OS.Linux.Exit.exit_group, OS.give] at h <;>
      (repeat' split at h) <;> (try cases h) <;> revert hp <;>
      simp [callPtrs, phasePtrs, dcPtrs] <;> exact Or.inr

/-- **The decoded phase's pointers are made by `pointer`** (`Table.call`). -/
theorem call_ptrs {ptr : Nat → Pt} {k : Nat} {ws : List Nat} {c : OS.Linux.Call Pt}
    (h : OS.Linux.Table.call ptr k ws = some c) : ∀ v ∈ callPtrs c, ∃ i, v = ptr i := by
  simp only [OS.Linux.Table.call, OS.Linux.Table.rows, List.lookup] at h
  repeat' split at h
  all_goals (try simp only [Option.bind, OS.Linux.Table.newfstatat] at h)
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; intro v hv; simp [callPtrs, phasePtrs, dcPtrs] at hv ⊢ <;>
        first | exact ⟨_, hv⟩ | (rcases hv with hv | hv <;> exact ⟨_, hv⟩))

end

/-! #### The raw entry's state triples -/

/-- **The pointers of a phase are pointers**: values `.ptr`, as `Sys.rawPointer` makes them. -/
def RawPtrsOk (c : OS.Linux.Call Val) : Prop := ∀ v ∈ callPtrs c, ∃ q, v = .ptr q

/-- What a section gives: a phase that goes on has pointers that are pointers (`RawPtrsOk`). -/
def RawRetOk : Sys.Ret → Prop
  | .next c => RawPtrsOk c
  | _ => True

/-- A replaced OS state keeps the invariant (`St.Ok` does not read it). -/
theorem Inv.setOs {s : St} (h : Inv m n s) (o : OS.State PosixExt) : Inv m n (s.setOs o) :=
  ⟨⟨h.1.1, h.1.2, h.1.3, h.1.4, h.1.5, h.1.6⟩, h.2⟩

/-- `List.forM` with a state invariant. -/
theorem ST.forM_list {γ : Type} {f : γ → M PUnit} (hf : ∀ x, ST P (f x) (fun _ s => P s)) :
    ∀ xs : List γ, ST P (xs.forM f) (fun _ s => P s)
  | [] => ST.pure _ fun _ h => h
  | x :: xs => (hf x).bind fun _ => ST.forM_list hf xs

/-- **The OS requests on the plain heap** (`osReqPlain`): the OS state read or replaced. -/
theorem ST.osReq {β : Type} (r : OSReq β) :
    ST (Inv m n) (LHeap.osReq (H := Mem) w r) (fun _ s => Inv m n s) := by
  show ST _ (osReqPlain r) _
  cases r with
  | get | peek _ _ => exact ST.get.bind fun _ => ST.pure _ fun _ h => h.2
  | set o => exact ST.modify fun s hs => hs.setOs o
  | lock _ | unlock _ | put _ _ _ => exact ST.pure _ fun _ h => h
  | update x o f g =>
    refine (ST.get.post fun _ _ h => h.2).bind fun _ => ?_
    dsimp only
    split
    · exact (ST.modify (Q := fun _ s => Inv m n s) fun s hs => hs.setOs _).bind fun _ =>
        ST.pure _ fun _ h => h
    · exact ST.pure _ fun _ h => h

/-- **The environment's answer** (`Sys.draw`): drawn from the environment oracle. -/
theorem ST.draw (q : OS.Ask) : ST (Inv m n) (Sys.draw (H := Mem) q) (fun _ s => Inv m n s) := by
  unfold Sys.draw
  split
  · exact ST.pure _ fun _ h => h
  · refine (ST.chooseEnv.post fun _ _ ⟨_, h, e⟩ => e ▸ h.bump _).bind fun _ => ?_
    exact (ST.chooseEnvs (fun _ h => h.bump _) _).bind fun _ => ST.pure _ fun _ h => h.2

/-- **The source's word at a point of a call** (`Sys.src`): the OS state replaced, answers
drawn. -/
theorem ST.src (cfg : SemCfg) (p : Sys.Point) :
    ST (Inv m n) (Sys.src (H := Mem) cfg p) (fun _ s => Inv m n s) := by
  unfold Sys.src
  split
  · exact ST.pure _ fun _ h => h
  · refine (ST.osReq _).bind fun _ => ?_
    split
    · exact ST.unsupported _
    · exact ((ST.chooseEnvs (fun _ h => h.bump _) _).post fun _ _ h => h.2).bind fun _ =>
        (ST.osReq _).bind fun _ => ST.pure _ fun _ h => h

/-- **The answer to a question** (`Sys.answer`): the source's numbers, or drawn. -/
theorem ST.answer (cfg : SemCfg) (q : OS.Ask) :
    ST (Inv m n) (Sys.answer (H := Mem) cfg q) (fun _ s => Inv m n s) := by
  unfold Sys.answer
  split
  · exact ST.pure _ fun _ h => h
  · refine (ST.src cfg _).bind fun r => ?_
    cases r
    · exact ST.draw _
    · exact ST.pure _ fun _ h => h

/-- The start's answers (`Sys.startAnswers`): configured or drawn. -/
theorem ST.startAnswers (cfg : SemCfg) :
    ST (Inv m n) (Sys.startAnswers (H := Mem) cfg) (fun _ s => Inv m n s) := by
  unfold Sys.startAnswers
  split
  · exact ST.pure _ fun _ h => h
  · refine (ST.chooseEnv.post fun _ _ ⟨_, h, e⟩ => e ▸ h.bump _).bind fun _ => ?_
    exact (ST.chooseEnvs (fun _ h => h.bump _) _).bind fun _ => ST.pure _ fun _ h => h.2

/-- **The start** at the first OS entry (`Sys.ensureStarted`): the OS state replaced. -/
theorem ST.ensureStarted (cfg : SemCfg) :
    ST (Inv m n) (Sys.ensureStarted (H := Mem) cfg) (fun _ s => Inv m n s) := by
  unfold Sys.ensureStarted
  refine (ST.osReq _).bind fun _ => ?_
  split
  · exact ST.pure _ fun _ h => h
  · exact (ST.startAnswers cfg).bind fun _ => ST.osReq _

/-- **The registers' words** (`Sys.rawWords`): on `i64` registers, UB or the words. -/
theorem ST.rawWords : ∀ {vs : List Val}, (∀ v ∈ vs, v.hasTy (.int 64) = true) →
    ST P (Sys.rawWords (H := Mem) vs) (fun _ s => P s)
  | [], _ => by rw [Sys.rawWords]; exact ST.pure _ fun _ h => h
  | v :: vs, hv => by
    obtain ⟨x, rfl⟩ := Typing.int_iff.mp (hv _ (List.mem_cons_self ..))
    rw [Sys.rawWords]
    simp only [Val.asInt_int, pure_bind]
    exact (ST.getDefined _ x).bind fun _ => (ST.rawWords fun u hu =>
      hv u (List.mem_cons_of_mem _ hu)).bind fun _ => ST.pure _ fun _ h => h

/-- **The decoding** (`Sys.rawDecode`): UB, `unsupported`, or a phase whose pointers are
pointers. -/
theorem ST.rawDecode (mem : Bool) {num : Val} {args : List Val} (hn : num.hasTy (.int 64) = true)
    (ha : ∀ v ∈ args, v.hasTy (.int 64) = true) :
    ST P (Sys.rawDecode (H := Mem) mem num args) (fun c s => RawPtrsOk c ∧ P s) := by
  unfold Sys.rawDecode
  refine (ST.rawWords (by simpa using hn)).bind fun _ => (ST.rawWords ha).bind fun _ => ?_
  refine (ST.get.post fun _ _ h => h.2).bind fun s₀ => ?_
  split
  · exact ST.unsupported _
  · rename_i c hc
    have hp : RawPtrsOk c := fun v hv => by
      obtain ⟨i, rfl⟩ := call_ptrs hc v hv; exact ⟨_, rfl⟩
    dsimp only
    split
    · exact ST.ub_bind _
    · exact ST.pure _ fun _ h => ⟨hp, h⟩

/-- The stored bytes have the stored type (`Sys.rawBytesVal`). -/
theorem rawBytesVal_hasTy (bs : List UInt8) :
    (Sys.rawBytesVal bs).hasTy (.arr bs.length (.int 8)) = true := by
  simp only [Sys.rawBytesVal, Val.hasTy, List.length_map, BEq.rfl, Bool.true_and]
  exact Typing.allHaveTy_iff.mpr fun x hx => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx; simp [Val.hasTy]

/-- **A copy in** (`Sys.rawCopyIn`) at a pointer: the checked load of `llvm.memcpy`'s source. -/
theorem ST.rawCopyIn (bulk : Option Nat) {p : Val} (hp : ∃ q, p = .ptr q) (len : Nat) :
    ST (Inv m n) (Sys.rawCopyIn (H := Mem) bulk p len) (fun _ s => Inv m n s) := by
  obtain ⟨q, rfl⟩ := hp
  unfold Sys.rawCopyIn
  simp only [Val.asPtr_ptr, pure_bind]
  split
  · exact ST.pure _ fun _ h => h
  refine (ST.resolveP _ _ _).bind fun _ => (ST.checkRead _ _).bind fun _ => ?_
  split
  · exact (ST.map (Q := fun _ s => Inv m n s) (ST.derefPtr _ _ _)).bind fun _ =>
      ST.unsupported_bind _
  rw [access_mem, memAccess_load]
  refine ((ST.loadViaMasked _ _ _ _ _).post fun _ _ h => h.2).bind fun _ => ?_
  refine (ST.poisonInits _).bind fun _ => ?_
  split
  · exact ST.pure _ fun _ h => h
  · exact ST.ub _

/-- **A copy out** (`Sys.rawCopyOut`) at a pointer: the checked store of `llvm.memcpy`'s
destination. -/
theorem ST.rawCopyOut (bulk : Option Nat) {p : Val} (hp : ∃ q, p = .ptr q) (bs : List UInt8) :
    ST (Inv m n) (Sys.rawCopyOut (H := Mem) bulk p bs) (fun _ s => Inv m n s) := by
  obtain ⟨q, rfl⟩ := hp
  unfold Sys.rawCopyOut
  simp only [Val.asPtr_ptr, pure_bind]
  split
  · exact ST.pure _ fun _ h => h
  refine (ST.resolveP _ _ _).bind fun _ => (ST.checkEffect_discard _ _ _).bind fun _ => ?_
  rw [access_mem, memAccess_store]
  split
  · exact (ST.map (Q := fun _ s => Inv m n s) (ST.derefPtr _ _ _)).bind fun _ =>
      ST.unsupported_bind _
  · exact ST.storeVia (rawBytesVal_hasTy bs) _ _ _

/-- **One run of a section** (`OSOps.run`) through an instance whose steps keep `I`: a result, if
any, is one of the section's transitions. -/
theorem ST.osRun {I : St → Prop} (O : OS.OSOps Outcome St Event St Val PosixExt) {A R : Type}
    (sp : OS.Spec PosixExt A Val R) (a : A)
    (hget : ST I O.get (fun _ s => I s)) (hset : ∀ o, ST I (O.set o) (fun _ s => I s))
    (hlock : ∀ x, ST I (O.lock x) (fun _ s => I s))
    (hunlock : ∀ x, ST I (O.unlock x) (fun _ s => I s))
    (hpeek : ∀ x o, ST I (O.peek x o) (fun _ s => I s))
    (hput : ∀ x o v, ST I (O.put x o v) (fun _ s => I s))
    (hupd : ∀ x o f g, ST I (O.update x o f g) (fun _ s => I s))
    (hin : ∀ s vs p k, sp.copyIn a s vs = some (p, k) → ST I (O.copyIn p k) (fun _ s => I s))
    (hout : ∀ ans seen s p b, (sp.step a ans seen s).2.copyOut = some (p, b) →
      ST I (O.copyOut p b) (fun _ s => I s))
    (hask : ∀ q, ST I (O.ask q) (fun _ s => I s))
    (hemit : ∀ e, ST I (O.emit e) (fun _ s => I s)) :
    ST I (O.run sp a) (fun r s =>
      (∀ x, r = some x → ∃ ans seen s₁, (sp.step a ans seen s₁).2.result = x) ∧
        I s) := by
  unfold OS.OSOps.run OS.OSOps.lockAll OS.OSOps.unlockAll OS.OSOps.peekAll OS.OSOps.putAll
    OS.OSOps.emitAll
  refine hget.bind fun s₀ => ?_
  split
  · refine (ST.forM_list hlock _).bind fun _ => ?_
    refine ((ST.mapM_list I (fun _ _ => True) fun _ _ => (hpeek _ _).post
      fun _ _ h => ⟨trivial, h⟩).post fun _ _ h => h.2).bind fun vs => ?_
    dsimp only
    split <;> refine ST.bind (R := fun _ s => I s) ?_ fun bytes => ?_
    all_goals first
      | exact hin _ _ _ _ ‹_›
      | exact ST.pure _ fun _ h => h
      | (split <;> refine ST.bind (R := fun _ s => I s) ?_ fun u => ?_)
    all_goals first
      | exact ST.map (Q := fun _ s => I s) (hupd _ _ _ _)
      | exact ST.pure _ fun _ h => h
      | refine (hask _).bind fun ans => hget.bind fun s₁ => ?_
    all_goals
      refine (hset _).bind fun _ => ?_
      split <;> (try refine (hout _ _ _ _ _ ‹_›).bind fun _ => ?_) <;>
        exact (ST.forM_list (fun _ => hput _ _ _) _).bind fun _ =>
          (ST.forM_list hunlock _).bind fun _ => (ST.forM_list hemit _).bind fun _ =>
          ST.pure _ fun _ h => ⟨fun _ hx => ⟨_, _, _, Option.some.inj hx⟩, h⟩
  · exact ST.pure _ fun _ h => ⟨fun _ hx => (by cases hx), h⟩

/-- What a section of the kernel's table gives (`Sys.retOf`), from a phase whose pointers are
pointers. -/
theorem ST.retOf {c : OS.Linux.Call Val} (hc : RawPtrsOk c)
    {x : M (Option (OS.Linux.Next (OS.Linux.Call Val)))}
    (hx : ST (Inv m n) x (fun r s => (∀ y, r = some y → ∃ ans seen s₁,
      ((OS.Linux.Table.spec (X := PosixExt)).step c ans seen s₁).2.result = y) ∧ Inv m n s)) :
    ST (Inv m n) (x >>= Sys.retOf) (fun r s => RawRetOk r ∧ Inv m n s) := by
  refine hx.bind fun r => ST.pure_pre fun hr => ?_
  rcases r with _ | (_ | c' | _ | _ | _) <;> simp only [Sys.retOf]
  · exact ST.unsupported _
  · exact ST.pure _ fun _ h => ⟨trivial, h⟩
  · obtain ⟨ans, seen, s₁, he⟩ := hr _ rfl
    exact ST.pure _ fun _ h => ⟨fun v hv => hc v (spec_step c ans seen s₁ he v hv), h⟩
  · exact ST.pure _ fun _ h => ⟨trivial, h⟩
  · exact ST.pure _ fun _ h => ⟨trivial, h⟩
  · exact ST.unsupported _

/-- **A section with both copies** (`Sys.rawSection`, `Sys.rawOps`). -/
theorem ST.rawSection (cfg : SemCfg) {c : OS.Linux.Call Val} (hc : RawPtrsOk c) :
    ST (Inv m n) (Sys.rawSection (H := Mem) cfg c) (fun r s => RawRetOk r ∧ Inv m n s) :=
  ST.retOf hc (ST.osRun _ _ c (ST.osReq _) (fun _ => ST.osReq _) (fun _ => ST.osReq _)
    (fun _ => ST.osReq _) (fun _ _ => ST.osReq _) (fun _ _ _ => ST.osReq _)
    (fun _ _ _ _ => ST.osReq _)
    (fun _ _ _ _ h => ST.rawCopyIn _ (hc _ ((spec_copies c).1 _ _ _ _ h)) _)
    (fun _ _ _ _ _ h => ST.rawCopyOut _ (hc _ ((spec_copies c).2 _ _ _ _ _ h)) _)
    (fun _ => ST.answer cfg _) (fun _ => (ST.src cfg _).bind fun _ => ST.emit _))

/-- **A section that copies nothing** (`Sys.quietSection`, `Sys.quietOps`). -/
theorem ST.quietSection (cfg : SemCfg) {c : OS.Linux.Call Val} (hc : RawPtrsOk c) :
    ST (Inv m n) (Sys.quietSection (H := Mem) cfg c) (fun r s => RawRetOk r ∧ Inv m n s) :=
  ST.retOf hc (ST.osRun _ _ c (ST.osReq _) (fun _ => ST.osReq _) (fun _ => ST.osReq _)
    (fun _ => ST.osReq _) (fun _ _ => ST.osReq _) (fun _ _ _ => ST.osReq _)
    (fun _ _ _ _ => ST.osReq _) (fun _ _ _ _ _ => ST.unsupported _)
    (fun _ _ _ _ _ _ => ST.unsupported _) (fun _ => ST.answer cfg _)
    (fun _ => (ST.src cfg _).bind fun _ => ST.emit _))

/-- **A section that only copies in** (`Sys.inSection`, `Sys.inOps`). -/
theorem ST.inSection (cfg : SemCfg) {c : OS.Linux.Call Val} (hc : RawPtrsOk c) :
    ST (Inv m n) (Sys.inSection (H := Mem) cfg c) (fun r s => RawRetOk r ∧ Inv m n s) :=
  ST.retOf hc (ST.osRun _ _ c (ST.osReq _) (fun _ => ST.osReq _) (fun _ => ST.osReq _)
    (fun _ => ST.osReq _) (fun _ _ => ST.osReq _) (fun _ _ _ => ST.osReq _)
    (fun _ _ _ _ => ST.osReq _)
    (fun _ _ _ _ h => ST.rawCopyIn _ (hc _ ((spec_copies c).1 _ _ _ _ h)) _)
    (fun _ _ _ _ _ _ => ST.unsupported _) (fun _ => ST.answer cfg _)
    (fun _ => (ST.src cfg _).bind fun _ => ST.emit _))

/-- **The quiet sections** (`Sys.rawQuiet`), by induction on the fuel. -/
theorem ST.rawQuiet (cfg : SemCfg) : ∀ (k : Nat) {c : OS.Linux.Call Val}, RawPtrsOk c →
    ST (Inv m n) (Sys.rawQuiet (H := Mem) cfg k c) (fun r s => RawRetOk r ∧ Inv m n s)
  | 0, _, _ => by rw [Sys.rawQuiet]; exact ST.unsupported _
  | k + 1, c, hc => by
    rw [Sys.rawQuiet]
    split
    · exact ST.pure _ fun _ h => ⟨hc, h⟩
    · refine (ST.quietSection cfg hc).bind fun r => ST.pure_pre fun hr => ?_
      cases r with
      | next c' => exact ST.rawQuiet cfg k hr
      | _ => exact ST.pure _ fun _ h => ⟨hr, h⟩

/-- **The sections from the first copying phase** (`Sys.rawCopying`). -/
theorem ST.rawCopying (cfg : SemCfg) {c : OS.Linux.Call Val} (hc : RawPtrsOk c) :
    ST (Inv m n) (Sys.rawCopying (H := Mem) cfg c) (fun r s => RawRetOk r ∧ Inv m n s) := by
  unfold Sys.rawCopying
  refine ST.bind (R := fun r s => RawRetOk r ∧ Inv m n s) ?_ fun r => ST.pure_pre fun hr => ?_
  · split
    · refine (ST.inSection cfg hc).bind fun r => ST.pure_pre fun hr => ?_
      cases r with
      | next c' => exact ST.rawQuiet cfg _ hr
      | _ => exact ST.pure _ fun _ h => ⟨hr, h⟩
    · exact ST.pure _ fun _ h => ⟨hc, h⟩
  cases r with
  | next c' =>
    refine (ST.rawSection cfg hr).bind fun r => ST.pure_pre fun hr => ?_
    cases r with
    | next c'' => exact ST.rawQuiet cfg _ hr
    | _ => exact ST.pure _ fun _ h => ⟨hr, h⟩
  | _ => exact ST.pure _ fun _ h => ⟨hr, h⟩

/-- **A whole call in one step** (`Sys.rawWhole`): quiet sections, then copying ones. -/
theorem ST.rawWhole (cfg : SemCfg) {c : OS.Linux.Call Val} (hc : RawPtrsOk c) :
    ST (Inv m n) (Sys.rawWhole (H := Mem) cfg c) (fun r s => RawRetOk r ∧ Inv m n s) := by
  unfold Sys.rawWhole
  refine (ST.rawQuiet cfg _ hc).bind fun r => ST.pure_pre fun hr => ?_
  cases r with
  | next c' => exact ST.rawCopying cfg hr
  | _ => exact ST.pure _ fun _ h => ⟨hr, h⟩

/-- **The raw entry, whole in one step** (`Sys.raw`), on `i64` registers. -/
theorem ST.raw (cfg : SemCfg) (mem : Bool) {num : Val} {args : List Val}
    (hn : num.hasTy (.int 64) = true) (ha : ∀ v ∈ args, v.hasTy (.int 64) = true) :
    ST (Inv m n) (Sys.raw (H := Mem) cfg mem num args) (fun _ s => Inv m n s) := by
  unfold Sys.raw
  refine (ST.rawDecode mem hn ha).bind fun c => ST.pure_pre fun hc => ?_
  unfold Sys.onMain
  split
  · exact (ST.ensureStarted cfg).bind fun _ => (ST.src cfg _).bind fun _ =>
      ((ST.rawWhole cfg hc).post fun _ _ h => h.2).bind fun _ =>
        (ST.src cfg _).bind fun _ => ST.pure _ fun _ h => h
  · exact ST.unsupported _

/-- Arguments of the types `t, …, t`. -/
theorem haveTys_replicate {t : Ty} : ∀ {k : Nat} {vs : List Val},
    Val.haveTys vs (List.replicate k t) = true → ∀ v ∈ vs, v.hasTy t = true
  | 0, [], _ => by simp
  | 0, _ :: _, h | _ + 1, [], h => by simp [Val.haveTys] at h
  | k + 1, v :: vs, h => by
    simp only [List.replicate_succ, Val.haveTys, Bool.and_eq_true] at h
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact h.1
    · exact haveTys_replicate h.2 u hu

/-- **The intrinsics** (`IntrinsicOk`). -/
theorem intrinsicOk (cfg : SemCfg) : IntrinsicOk cfg m := by
  intro i fty args n hsig hargs himm
  cases i with
  | lifetimeStart | lifetimeEnd =>
    simp only [Intrinsic.sigOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not,
      Bool.not_true] at hsig
    obtain ⟨-, hp, hr⟩ := hsig
    rw [hp] at hargs
    obtain ⟨p, rfl, hp'⟩ := args_one hargs
    obtain ⟨q, rfl⟩ := Typing.ptr_iff.mp hp'
    simp only [Intrinsic.exec, Val.asPtr_ptr, pure_bind]
    refine (ST.memWrite_inv (fun _ _ => Mem.lifetime_noIll _ _) fun s mm hs h => ?_).bind
      fun _ => ST.pure _ fun _ h => ⟨by rw [hr]; rfl, h⟩
    rw [Mem.lifetime_frames h, hs.frames]
  | assume =>
    simp only [Intrinsic.sigOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not,
      Bool.not_true] at hsig
    obtain ⟨-, hp, hr⟩ := hsig
    rw [hp] at hargs
    obtain ⟨c, rfl, hc⟩ := args_one hargs
    obtain ⟨x, rfl⟩ := Typing.int_iff.mp hc
    simp only [Intrinsic.exec, Val.asInt_int, pure_bind]
    split
    · exact ST.pure _ fun _ h => ⟨by rw [hr]; rfl, h⟩
    · exact ST.ub _
  | expect =>
    simp only [Intrinsic.sigOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not,
      Bool.not_true] at hsig
    obtain ⟨-, -, hp⟩ := hsig
    rw [hp] at hargs
    obtain ⟨a, b, rfl, ha, -⟩ := args_two hargs
    simp only [Intrinsic.exec]
    exact ST.pure _ fun _ h => ⟨ha, h⟩
  | umin | umax | smin | smax | saddSat | uaddSat | ssubSat | usubSat | ushlSat | sshlSat =>
    simp only [Intrinsic.sigOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not,
      Bool.not_true] at hsig
    obtain ⟨-, hil, hp⟩ := hsig
    rw [hp] at hargs
    obtain ⟨a, b, rfl, ha, hb⟩ := args_two hargs
    simp only [Intrinsic.exec, IBinIntr.ofIntrinsic]
    exact ST.lanes2 (Or.inl hil) _ ha hb
  | fabs =>
    simp only [Intrinsic.sigOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not,
      Bool.not_true] at hsig
    obtain ⟨-, hil, hp⟩ := hsig
    rw [hp] at hargs
    obtain ⟨a, rfl, ha⟩ := args_one hargs
    simp only [Intrinsic.exec]
    exact ST.lanes1 (Or.inr hil) _ ha
  | copysign =>
    simp only [Intrinsic.sigOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not,
      Bool.not_true] at hsig
    obtain ⟨-, hil, hp⟩ := hsig
    rw [hp] at hargs
    obtain ⟨a, b, rfl, ha, hb⟩ := args_two hargs
    simp only [Intrinsic.exec]
    exact ST.lanes2 (Or.inr hil) _ ha hb
  | ctpop | bitreverse =>
    simp only [Intrinsic.sigOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not,
      Bool.not_true] at hsig
    obtain ⟨-, hil, hp⟩ := hsig
    rw [hp] at hargs
    obtain ⟨a, rfl, ha⟩ := args_one hargs
    simp only [Intrinsic.exec]
    exact ST.lanes1 (Or.inl hil) _ ha
  | bswap =>
    simp only [Intrinsic.sigOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not,
      Bool.not_true] at hsig
    obtain ⟨-, ⟨hil, hp⟩, -⟩ := hsig
    rw [hp] at hargs
    obtain ⟨a, rfl, ha⟩ := args_one hargs
    simp only [Intrinsic.exec]
    exact ST.lanes1 (Or.inl hil) _ ha
  | abs | ctlz | cttz =>
    simp only [Intrinsic.sigOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not,
      Bool.not_true] at hsig
    obtain ⟨-, hil, hp⟩ := hsig
    rw [hp] at hargs
    obtain ⟨a, b, rfl, ha, hb⟩ := args_two hargs
    have hlit := imm_second rfl (by simp [Intrinsic.immArgs]) himm
    simp only [Intrinsic.exec]
    exact (ST.immBool hlit hb).bind fun _ => ST.lanes1 (Or.inl hil) _ ha
  | fma | fmuladd =>
    simp only [Intrinsic.sigOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not,
      Bool.not_true] at hsig
    obtain ⟨-, hf, hp⟩ := hsig
    rw [hp] at hargs
    obtain ⟨a, b, c, rfl, ha, hb, hc⟩ := args_three hargs
    cases hr : fty.ret with
    | fp f =>
      rw [hr] at ha hb hc
      first
        | (rw [Intrinsic.exec_fma, hr]; exact ST.fmaVal cfg.fp ha hb hc)
        | (rw [Intrinsic.exec_fmuladd, hr]; exact ST.fmuladdVal cfg.fp ha hb hc)
    | _ => rw [hr] at hf; cases hf
  | sqrt =>
    simp only [Intrinsic.sigOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not,
      Bool.not_true] at hsig
    obtain ⟨-, hfl, hp⟩ := hsig
    rw [hp] at hargs
    obtain ⟨a, rfl, ha⟩ := args_one hargs
    exact ST.exec_fUnary (i := .sqrt) (.inl rfl) _ hfl ha
  | fround d =>
    simp only [Intrinsic.sigOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not,
      Bool.not_true] at hsig
    obtain ⟨-, hfl, hp⟩ := hsig
    rw [hp] at hargs
    obtain ⟨a, rfl, ha⟩ := args_one hargs
    exact ST.exec_fUnary (i := .fround d) (.inr ⟨d, rfl⟩) _ hfl ha
  | fminmax k =>
    simp only [Intrinsic.sigOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not,
      Bool.not_true] at hsig
    obtain ⟨-, hfl, hp⟩ := hsig
    rw [hp] at hargs
    obtain ⟨a, b, rfl, ha, hb⟩ := args_two hargs
    exact ST.exec_fMinMax k _ hfl ha hb
  | ucmp =>
    have : ∃ pt, fty.params = [pt, pt] ∧ pt.isIntLike = true ∧ fty.ret.isIntLike = true ∧
        fty.ret.boolLike = pt.boolLike := by
      simp only [Intrinsic.sigOk, Bool.and_eq_true] at hsig
      obtain ⟨-, h⟩ := hsig
      split at h
      · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
        obtain ⟨⟨⟨⟨rfl, hpi⟩, hri⟩, hbl⟩, -⟩ := h
        exact ⟨_, ‹fty.params = [_, _]›, hpi, hri, hbl⟩
      · cases h
    obtain ⟨pt, hp, hpi, hri, hbl⟩ := this
    rw [hp] at hargs
    obtain ⟨a, b, rfl, ha, hb⟩ := args_two hargs
    exact ST.exec_cmp3 (i := .ucmp) (.inl rfl) _ hp hpi hri hbl ha hb
  | scmp =>
    have : ∃ pt, fty.params = [pt, pt] ∧ pt.isIntLike = true ∧ fty.ret.isIntLike = true ∧
        fty.ret.boolLike = pt.boolLike := by
      simp only [Intrinsic.sigOk, Bool.and_eq_true] at hsig
      obtain ⟨-, h⟩ := hsig
      split at h
      · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
        obtain ⟨⟨⟨⟨rfl, hpi⟩, hri⟩, hbl⟩, -⟩ := h
        exact ⟨_, ‹fty.params = [_, _]›, hpi, hri, hbl⟩
      · cases h
    obtain ⟨pt, hp, hpi, hri, hbl⟩ := this
    rw [hp] at hargs
    obtain ⟨a, b, rfl, ha, hb⟩ := args_two hargs
    exact ST.exec_cmp3 (i := .scmp) (.inr rfl) _ hp hpi hri hbl ha hb
  | fshl | fshr =>
    simp only [Intrinsic.sigOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not,
      Bool.not_true] at hsig
    obtain ⟨-, hil, hp⟩ := hsig
    rw [hp] at hargs
    obtain ⟨a, b, c, rfl, ha, hb, hc⟩ := args_three hargs
    simp only [Intrinsic.exec]
    exact ST.lanes3 (Or.inl hil) _ ha hb hc
  | trap | sideeffect | noaliasScopeDecl =>
    simp only [Intrinsic.sigOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not,
      Bool.not_true] at hsig
    obtain ⟨-, hp, hr⟩ := hsig
    rw [hp] at hargs
    rw [args_zero hargs]
    first
      | (simp only [Intrinsic.exec]; exact ST.throw (e := .trap) trivial)
      | (simp only [Intrinsic.exec]
         exact (ST.emit _).bind fun _ => ST.pure _ fun _ h => ⟨by rw [hr]; rfl, h⟩)
      | (simp only [Intrinsic.exec]; exact ST.pure _ fun _ h => ⟨by rw [hr]; rfl, h⟩)
  | objectsize => simp only [Intrinsic.exec]; exact ST.unsupported _
  | assumeNonnull =>
    simp only [Intrinsic.sigOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not,
      Bool.not_true] at hsig
    obtain ⟨-, hp, hr⟩ := hsig
    rw [hp] at hargs
    obtain ⟨p, rfl, hp'⟩ := args_one hargs
    obtain ⟨q, rfl⟩ := Typing.ptr_iff.mp hp'
    simp only [Intrinsic.exec, Val.asPtr_ptr, pure_bind]
    repeat' (first
      | exact ST.ub _
      | exact ST.unsupported _
      | exact ST.pure _ fun _ h => ⟨by rw [hr]; rfl, h⟩
      | refine (ST.fixedR _).bind fun _ => ?_
      | split)
  | ptrmask =>
    simp only [Intrinsic.sigOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not,
      Bool.not_true] at hsig
    obtain ⟨-, hp, hr⟩ := hsig
    rw [hp] at hargs
    obtain ⟨a, b, rfl, ha, hb⟩ := args_two hargs
    obtain ⟨q, rfl⟩ := Typing.ptr_iff.mp ha
    obtain ⟨x, rfl⟩ := Typing.int_iff.mp hb
    simp only [Intrinsic.exec, Val.asPtr_ptr, Val.asInt_int, pure_bind]
    repeat' (first
      | exact ST.unsupported _
      | exact ST.unsupported_bind _
      | exact ST.pure _ fun _ h => ⟨by rw [hr]; rfl, h⟩
      | refine (ST.fixedOf _).bind fun _ => ?_
      | refine (ST.get.post fun _ _ h => h.2).bind fun _ => ?_
      | split)
  | returnAddress =>
    simp only [Intrinsic.sigOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not,
      Bool.not_true] at hsig
    obtain ⟨-, hp, -⟩ := hsig
    rw [hp] at hargs
    obtain ⟨a, rfl, -⟩ := args_one hargs
    simp only [Intrinsic.exec]; exact ST.unsupported _
  | loadRelative =>
    have hp : ∃ w, fty.params = [.ptr, .int w] := by
      simp only [Intrinsic.sigOk, Bool.and_eq_true] at hsig
      obtain ⟨-, -, h⟩ := hsig
      split at h
      · rename_i w heq; exact ⟨w, heq⟩
      · cases h
    have hr : fty.ret = .ptr := by
      simp only [Intrinsic.sigOk, Bool.and_eq_true, beq_iff_eq] at hsig; exact hsig.2.1
    obtain ⟨w, hp⟩ := hp
    rw [hp] at hargs
    obtain ⟨a, b, rfl, ha, hb⟩ := args_two hargs
    obtain ⟨q, rfl⟩ := Typing.ptr_iff.mp ha
    obtain ⟨x, rfl⟩ := Typing.int_iff.mp hb
    simp only [Intrinsic.exec, Val.asPtr_ptr, Val.asInt_int, pure_bind, hp]
    refine (ST.checkRead _ _).bind fun r => ?_
    obtain ⟨ur, pz⟩ := r
    (try dsimp only)
    rw [access_mem, memAccess_load]
    refine (ST.loadViaMasked _ _ _ _ _).bind fun v => ST.pure_pre fun _ => ?_
    refine (ST.fixedR _).bind fun _ => ?_
    repeat' (first
      | exact ST.unsupported _
      | exact ST.pure _ fun _ h => ⟨by rw [hr]; rfl, h⟩
      | split)
  | assumeKnown =>
    have hr : fty.ret = .void := by
      simp only [Intrinsic.sigOk, Bool.and_eq_true, beq_iff_eq] at hsig; exact hsig.2.1
    have hp : fty.params = [.ptr] ∨ ∃ aw ow, fty.params = [.ptr, .int aw, .int ow] := by
      simp only [Intrinsic.sigOk, Bool.and_eq_true] at hsig
      obtain ⟨-, -, h⟩ := hsig
      split at h
      · rename_i heq; exact Or.inl heq
      · rename_i aw ow heq; exact Or.inr ⟨aw, ow, heq⟩
      · cases h
    rcases hp with hp | ⟨aw, ow, hp⟩
    · rw [hp] at hargs
      obtain ⟨p, rfl, hp'⟩ := args_one hargs
      obtain ⟨q, rfl⟩ := Typing.ptr_iff.mp hp'
      simp only [Intrinsic.exec, Val.asPtr_ptr, pure_bind]
      refine (ST.fixedR _).bind fun _ => ?_
      split
      · exact ST.unsupported _
      · exact ST.pure _ fun _ h => ⟨by rw [hr]; rfl, h⟩
    · rw [hp] at hargs
      obtain ⟨p, a, o, rfl, hp', ha, ho⟩ := args_three hargs
      obtain ⟨q, rfl⟩ := Typing.ptr_iff.mp hp'
      obtain ⟨x, rfl⟩ := Typing.int_iff.mp ha
      obtain ⟨y, rfl⟩ := Typing.int_iff.mp ho
      simp only [Intrinsic.exec, hp, Val.asPtr_ptr, Val.asInt_int, pure_bind]
      refine (ST.fixedR _).bind fun _ => ?_
      split
      · exact ST.unsupported _
      · exact ST.pure _ fun _ h => ⟨by rw [hr]; rfl, h⟩
  | gpu g =>
    cases g with
    | sreg r d =>
      simp only [Intrinsic.sigOk, GpuIntrinsic.sigOk, Bool.and_eq_true, beq_iff_eq,
        Bool.not_eq_eq_eq_not, Bool.not_true] at hsig
      obtain ⟨-, hp, hr⟩ := hsig
      rw [hp] at hargs
      rw [args_zero hargs]
      simp only [Intrinsic.exec]
      split
      · exact ST.pure _ fun _ hs => ⟨by rw [hr]; rfl, hs⟩
      · exact ST.unsupported _
    | barrierSync =>
      simp only [Intrinsic.sigOk, GpuIntrinsic.sigOk, Bool.and_eq_true, beq_iff_eq,
        Bool.not_eq_eq_eq_not, Bool.not_true] at hsig
      obtain ⟨-, -, hr⟩ := hsig
      simp only [Intrinsic.exec]
      split
      · split
        · exact ST.pure _ fun _ hs => ⟨by rw [hr]; rfl, hs⟩
        · exact ST.unsupported _
      · exact ST.unsupported _
    | isspacep sp =>
      simp only [Intrinsic.sigOk, GpuIntrinsic.sigOk, Bool.and_eq_true, beq_iff_eq,
        Bool.not_eq_eq_eq_not, Bool.not_true] at hsig
      obtain ⟨-, ⟨-, -⟩, hr⟩ := hsig
      simp only [Intrinsic.exec]
      split
      · refine (ST.fixedR _).bind fun a => ST.intro fun s₀ h => ?_
        split
        · exact ST.pure _ fun _ hs => ⟨by rw [hr]; rfl, hs ▸ h⟩
        · exact ST.unsupported _
      · simp only [pure_bind]
        refine ST.intro fun s₀ h => ?_
        split
        · exact ST.pure _ fun _ hs => ⟨by rw [hr]; rfl, hs ▸ h⟩
        · exact ST.unsupported _
  | stacksave =>
    simp only [Intrinsic.sigOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not,
      Bool.not_true] at hsig
    obtain ⟨-, hp, hr⟩ := hsig
    rw [hp] at hargs
    rw [args_zero hargs]
    simp only [Intrinsic.exec]
    refine (ST.chooseInt.post fun _ s ⟨s₀, h, hs⟩ => hs ▸ h.bump _).bind fun c => ?_
    refine (ST.liftMem_inv (R := fun _ => True) (k := n + 1)
      (fun s hs => Mem.stacksave_noIll (fun h0 => by have := hs.frames; rw [h0] at this; cases this) _)
      fun s q mm hs h => ⟨trivial, by rw [Mem.stacksave_frames h, hs.frames]⟩).bind fun q => ?_
    exact ST.pure _ fun _ h => ⟨by rw [hr]; rfl, h.2⟩
  | stackrestore =>
    simp only [Intrinsic.sigOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not,
      Bool.not_true] at hsig
    obtain ⟨-, hp, hr⟩ := hsig
    rw [hp] at hargs
    obtain ⟨p, rfl, hp'⟩ := args_one hargs
    obtain ⟨q, rfl⟩ := Typing.ptr_iff.mp hp'
    simp only [Intrinsic.exec, Val.asPtr_ptr, pure_bind]
    refine (ST.memWrite_inv (fun s hs => Mem.stackrestore_noIll
      (fun h0 => by have := hs.frames; rw [h0] at this; cases this) _) fun s mm hs h => ?_).bind
      fun _ => ST.pure _ fun _ h => ⟨by rw [hr]; rfl, h⟩
    rw [Mem.stackrestore_frames h, hs.frames]
  | ehTypeidFor =>
    simp only [Intrinsic.sigOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not,
      Bool.not_true] at hsig
    obtain ⟨-, hp, hr⟩ := hsig
    rw [hp] at hargs
    obtain ⟨p, rfl, hp'⟩ := args_one hargs
    simp only [Intrinsic.exec]
    exact (ST.typeidFor hp').post fun v s ⟨h1, h2⟩ => ⟨by rw [hr]; exact h1, h2⟩
  | vaStart =>
    simp only [Intrinsic.sigOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not,
      Bool.not_true] at hsig
    obtain ⟨-, hp, hr⟩ := hsig
    rw [hp] at hargs
    obtain ⟨p, rfl, hp'⟩ := args_one hargs
    simp only [Intrinsic.exec]
    exact (ST.vaStartExec hp').bind fun _ => ST.pure _ fun _ h => ⟨by rw [hr]; rfl, h⟩
  | vaEnd =>
    simp only [Intrinsic.sigOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not,
      Bool.not_true] at hsig
    obtain ⟨-, hp, hr⟩ := hsig
    rw [hp] at hargs
    obtain ⟨p, rfl, hp'⟩ := args_one hargs
    simp only [Intrinsic.exec]
    exact (ST.vaEndExec hp').bind fun _ => ST.pure _ fun _ h => ⟨by rw [hr]; rfl, h⟩
  | vaCopy =>
    simp only [Intrinsic.sigOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not,
      Bool.not_true] at hsig
    obtain ⟨-, hp, hr⟩ := hsig
    rw [hp] at hargs
    obtain ⟨d, s, rfl, hd, hs⟩ := args_two hargs
    simp only [Intrinsic.exec]
    exact (ST.vaCopyExec hd hs).bind fun _ => ST.pure _ fun _ h => ⟨by rw [hr]; rfl, h⟩
  | memcpy | memcpyInline | memmove =>
    have hp : ∃ w, fty.params = [.ptr, .ptr, .int w, .int 1] := by
      simp only [Intrinsic.sigOk, Bool.and_eq_true] at hsig
      obtain ⟨-, -, h⟩ := hsig
      split at h
      · rename_i w heq; exact ⟨w, heq⟩
      · cases h
    have hr : fty.ret = .void := by
      simp only [Intrinsic.sigOk, Bool.and_eq_true, beq_iff_eq] at hsig; exact hsig.2.1
    obtain ⟨w, hp⟩ := hp
    rw [hp] at hargs
    obtain ⟨d, sv, nv, vol, rfl, hd, hsv, hnv, hvol⟩ := args_four hargs
    have hlit : ∃ w x, vol = .int w (.val x) :=
      himm 3 (by simp [Intrinsic.immArgs]) vol rfl
    obtain ⟨dq, rfl⟩ := Typing.ptr_iff.mp hd
    obtain ⟨sq, rfl⟩ := Typing.ptr_iff.mp hsv
    simp only [Intrinsic.exec, Val.asPtr_ptr, pure_bind, hp, access_mem, memAccess_copy,
      memAccess_maskCopied]
    refine (ST.memLen hnv).bind fun len => ?_
    -- The pointers, resolved at their use (`PPtr.resolveP`): the rest holds for any pointers.
    refine (ST.resolveP _ _ _).bind fun dq => ?_
    refine (ST.resolveP _ _ _).bind fun sq => ?_
    refine (ST.immBool hlit hvol).bind fun vb => ?_
    refine (ST.volatileBulk _ _ _ _ _).bind fun _ => ?_
    -- The copy, then the poison of the source bytes read before the write (`Mem.maskCopied`).
    have tail : ∀ ur : List Nat, ST (Inv m (n + 1))
        (if ur.isEmpty = true then
            IR.volatileAfter vb >>= fun _ => (Pure.pure Val.unit : M Val) else
          IR.memWrite (fun mm => .ok (mm.maskCopied dq sq ur)) >>= fun _ =>
            IR.volatileAfter vb >>= fun _ => Pure.pure Val.unit)
        (fun v s => v.hasTy fty.ret = true ∧ Inv m (n + 1) s) := fun ur => by
      split
      · exact (ST.volatileAfter vb).bind fun _ => ST.pure _ fun _ h => ⟨by rw [hr]; rfl, h⟩
      · exact (ST.memWrite_ok fun mm => by rw [maskCopied_frames]).bind fun _ =>
          (ST.volatileAfter vb).bind fun _ => ST.pure _ fun _ h => ⟨by rw [hr]; rfl, h⟩
    have fin : ∀ (ur : List Nat) (pz : Option InitPz) (b : Prop) [Decidable b], ST (Inv m (n + 1))
        ((if b then IR.memWrite (·.memmove dq sq len) else IR.memWrite (·.memcpy dq sq len)) >>=
          fun _ => IR.poisonInits (InitPz.outside pz dq len) >>= fun _ =>
          (if ur.isEmpty = true then
              IR.volatileAfter vb >>= fun _ => (Pure.pure Val.unit : M Val) else
            IR.memWrite (fun mm => .ok (mm.maskCopied dq sq ur)) >>= fun _ =>
              IR.volatileAfter vb >>= fun _ => Pure.pure Val.unit))
        (fun v s => v.hasTy fty.ret = true ∧ Inv m (n + 1) s) := fun ur pz b _ => by
      split
      · exact (ST.memWrite_inv (fun _ _ => Mem.memmove_noIll _ _ _)
          fun s mm hs h => by rw [Mem.memmove_frames h, hs.frames]).bind fun _ =>
          (ST.poisonInits _).bind fun _ => tail ur
      · exact (ST.memWrite_inv (fun _ _ => Mem.memcpy_noIll _ _ _)
          fun s mm hs h => by rw [Mem.memcpy_frames h, hs.frames]).bind fun _ =>
          (ST.poisonInits _).bind fun _ => tail ur
    refine (ST.checkInlineRanges _ _ _ _).bind fun _ => ?_
    split
    · -- Over the cap: the effect checks, the access checks, the overlap, the deferred read's UB,
      -- then the refusal.
      refine (ST.checkRead _ _).bind fun r => ?_
      obtain ⟨_, pz⟩ := r
      dsimp only
      refine (ST.checkEffect_discard _ _ _).bind fun _ => ?_
      refine (ST.derefsUB _ _ _).bind fun _ => ?_
      refine (?_ : ST _ _ (fun _ s => Inv m (n + 1) s)).bind fun _ =>
        (ST.map (Q := fun _ s => Inv m (n + 1) s) (ST.derefPtr _ _ _)).bind fun _ =>
        (ST.map (Q := fun _ s => Inv m (n + 1) s) (ST.derefPtr _ _ _)).bind fun _ =>
        (ST.poisonInits _).bind fun _ => ST.unsupported_bind _
      split
      · refine (ST.map (Q := fun _ s => Inv m (n + 1) s) (ST.checkR _ _ _ _)).bind fun _ => ?_
        -- `memmove` has no overlap check; the copies check it before the source.
        first
          | exact ST.map (Q := fun _ s => Inv m (n + 1) s) (ST.checkR _ _ _ _)
          | exact (ST.copyOverlapUB _ _ _).bind fun _ =>
              ST.map (Q := fun _ s => Inv m (n + 1) s) (ST.checkR _ _ _ _)
          | (refine ST.bind (R := fun _ s => Inv m (n + 1) s) ?_ fun _ =>
                ST.map (Q := fun _ s => Inv m (n + 1) s) (ST.checkR _ _ _ _)
             split <;> first | exact ST.copyOverlapUB _ _ _ | exact ST.pure _ fun _ h => h)
      · exact ST.map (Q := fun _ s => Inv m (n + 1) s) (ST.checkR _ _ _ _)
      · exact ST.map (Q := fun _ s => Inv m (n + 1) s) (ST.checkR _ _ _ _)
      · exact ST.pure _ fun _ h => h
    split
    · refine (ST.checkRead _ _).bind fun r => (ST.checkEffect_discard _ _ _).bind fun _ => ?_
      obtain ⟨ur, pz⟩ := r
      exact fin ur pz _
    · exact fin [] none _
  | memset =>
    have hp : ∃ w, fty.params = [.ptr, .int 8, .int w, .int 1] := by
      simp only [Intrinsic.sigOk, Bool.and_eq_true] at hsig
      obtain ⟨-, -, h⟩ := hsig
      split at h
      · rename_i w heq; exact ⟨w, heq⟩
      · cases h
    have hr : fty.ret = .void := by
      simp only [Intrinsic.sigOk, Bool.and_eq_true, beq_iff_eq] at hsig; exact hsig.2.1
    obtain ⟨w, hp⟩ := hp
    rw [hp] at hargs
    obtain ⟨d, vv, nv, vol, rfl, hd, hvv, hnv, hvol⟩ := args_four hargs
    have hlit : ∃ w x, vol = .int w (.val x) :=
      himm 3 (by simp [Intrinsic.immArgs]) vol rfl
    obtain ⟨dq, rfl⟩ := Typing.ptr_iff.mp hd
    obtain ⟨x8, rfl⟩ := Typing.int_iff.mp hvv
    simp only [Intrinsic.exec, Val.asPtr_ptr, Val.asInt_int, pure_bind, hp]
    refine (ST.memLen hnv).bind fun len => ?_
    refine (ST.resolveP _ _ _).bind fun dq => ?_
    refine (ST.immBool hlit hvol).bind fun vb => ?_
    refine (ST.volatileBulk _ _ _ _ _).bind fun _ => ?_
    have fin : ST (Inv m (n + 1))
        (IR.memWrite (·.memset dq x8 len) >>= fun _ => (Pure.pure Val.unit : M Val))
        (fun v s => v.hasTy fty.ret = true ∧ Inv m (n + 1) s) :=
      (ST.memWrite_inv (fun _ _ => Mem.memset_noIll _ _ _)
          fun s mm hs h => by rw [Mem.memset_frames h, hs.frames]).bind fun _ =>
        ST.pure _ fun _ h => ⟨by rw [hr]; rfl, h⟩
    have body : ST (Inv m (n + 1))
        (if len ≠ 0 then discard (IR.checkEffect dq len true) >>= fun _ =>
            IR.volatileAfter vb >>= fun _ =>
            IR.memWrite (·.memset dq x8 len) >>= fun _ => (Pure.pure Val.unit : M Val)
          else IR.volatileAfter vb >>= fun _ =>
            IR.memWrite (·.memset dq x8 len) >>= fun _ => (Pure.pure Val.unit : M Val))
        (fun v s => v.hasTy fty.ret = true ∧ Inv m (n + 1) s) := by
      split
      · exact (ST.checkEffect_discard _ _ _).bind fun _ => (ST.volatileAfter vb).bind fun _ => fin
      · exact (ST.volatileAfter vb).bind fun _ => fin
    split
    · exact (ST.checkEffect_discard _ _ _).bind fun _ => (ST.derefPtr _ _ _).bind fun _ =>
        (ST.map (Q := fun _ s => Inv m (n + 1) s) (ST.checkR _ _ _ _)).bind fun _ =>
        ST.unsupported_bind _
    · exact body
  | assumeAlign =>
    have hp : ∃ aw ow, fty.params = [.ptr, .int aw, .int ow] := by
      simp only [Intrinsic.sigOk, Bool.and_eq_true] at hsig
      obtain ⟨-, -, h⟩ := hsig
      split at h
      · rename_i aw ow heq; exact ⟨aw, ow, heq⟩
      · cases h
    have hr : fty.ret = .void := by
      simp only [Intrinsic.sigOk, Bool.and_eq_true, beq_iff_eq] at hsig; exact hsig.2.1
    obtain ⟨aw, ow, hp⟩ := hp
    rw [hp] at hargs
    obtain ⟨p, a, o, rfl, hp', ha, ho⟩ := args_three hargs
    simp only [Intrinsic.exec, hp]
    exact (ST.assumeAlignExec hp' ha ho).bind fun _ => ST.pure _ fun _ h => ⟨by rw [hr]; rfl, h⟩
  | saddWithOverflow | uaddWithOverflow | ssubWithOverflow | usubWithOverflow | smulWithOverflow
  | umulWithOverflow =>
    have : ∃ et, fty.ret = .struct Bool.false [et, et.boolLike] ∧ fty.params = [et, et] ∧
        et.isIntLike = true := by
      simp only [Intrinsic.sigOk, Bool.and_eq_true] at hsig
      obtain ⟨-, h⟩ := hsig
      split at h
      · rename_i et o hret
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        exact ⟨et, by rw [hret, h.1.2], h.2, h.1.1⟩
      · cases h
    obtain ⟨et, hret, hp, hil⟩ := this
    rw [hp] at hargs
    obtain ⟨a, b, rfl, ha, hb⟩ := args_two hargs
    simp only [Intrinsic.exec, OvfIntr.ofIntrinsic, hret]
    cases et with
    | int w =>
      obtain ⟨x, rfl⟩ := Typing.int_iff.mp ha
      obtain ⟨y, rfl⟩ := Typing.int_iff.mp hb
      simp only [intLanes, Val.asInt_int, pure_bind, Bool.false_eq_true, ↓reduceIte,
        List.length_singleton, List.zipWith_cons_cons, List.zipWith_nil_left,
        List.map_cons, List.map_nil, IR.ofLanes]
      exact ST.pure _ fun _ h => ⟨by simp [Val.hasTy, Val.haveTys, Ty.boolLike], h⟩
    | vec k e =>
      cases e with
      | int w =>
        obtain ⟨as, rfl, hla, has⟩ := Typing.vec_iff.mp ha
        obtain ⟨bs, rfl, hlb, hbs⟩ := Typing.vec_iff.mp hb
        obtain ⟨xs, hxs, hlx⟩ := asIntLanes_eq has
        obtain ⟨ys, hys, hly⟩ := asIntLanes_eq hbs
        simp only [intLanes, hxs, hys, pure_bind, ↓reduceIte, show xs.length = ys.length by omega,
          IR.ofLanes]
        refine ST.pure _ fun _ h => ⟨?_, h⟩
        have hk : ∀ (α : Type) (zs : List α), zs.length = k → ∀ (w' : Nat) (g : α → PVal w'),
            (Val.ofLanes w' (zs.map g)).hasTy (.vec k (.int w')) = true := fun α zs hz w' g => by
          have := ofLanes_hasTy (zs.map g); rw [List.length_map, hz] at this; exact this
        simp only [Val.hasTy, Val.haveTys, Ty.boolLike, Bool.and_eq_true, Bool.and_true]
        refine ⟨hk _ _ ?_ _ _, hk _ _ ?_ _ _⟩ <;> simp [hlx, hly, hla, hlb]
      | _ => simp [Ty.isIntLike, Ty.sized, Ty.isScalar, Ty.scalarOf] at hil
    | _ => simp [Ty.isIntLike, Ty.sized, Ty.scalarOf] at hil
  | syscall k mem =>
    simp only [Intrinsic.sigOk, Bool.and_eq_true, beq_iff_eq] at hsig
    obtain ⟨-, ⟨-, hp⟩, hr⟩ := hsig
    rw [hp] at hargs
    cases args with
    | nil => simp [List.replicate_succ, Val.haveTys] at hargs
    | cons num regs =>
      have hall := haveTys_replicate hargs
      simp only [Intrinsic.exec]
      refine (ST.raw _ mem (hall _ (List.mem_cons_self ..)) fun v hv =>
        hall v (List.mem_cons_of_mem _ hv)).bind fun r => ?_
      cases r with
      | done r => exact ST.pure _ fun _ h => ⟨by rw [hr]; rfl, h⟩
      | exitGroup _ => exact ST.throw trivial
      | exitThread _ | next _ => exact ST.unsupported _

end LLVM2Lean.IR.Sound
