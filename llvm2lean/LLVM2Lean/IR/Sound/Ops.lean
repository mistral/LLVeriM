import LLVM2Lean.IR.Sound.Env
import LLVM2Lean.IR.Memory.DecodeTy

/-!
# The value operations of the instructions, on typed operands

(docs: types and values, "Values and their types"; instructions, "UB and poison of each memory
instruction")

Each operation an instruction or a constant expression performs, given operands of the types the
checker guarantees: it raises no `illFormed`, and its result has the instruction's result type.
-/

namespace LLVM2Lean.IR.Sound

open LLVM2Lean FVM LLVM2Lean.IR
variable {w : Who}

mutual
/-- `freeze` keeps every type of the value. -/
theorem freezeWith_sameTy (o : FreezeChoice) : ∀ (k : Nat) (v : Val),
    SameTy v (v.freezeWith o k).1
  | _, .int w a => SameTy.int _ _
  | _, .ptr p => SameTy.ptr _ _
  | k, .byte bs => SameTy.byte (Bytes.length_freezeWith o k bs)
  | k, .vec vs => by simp only [Val.freezeWith]; exact SameTy.vec (freezeList_sameTy o k vs)
  | k, .agg vs => by simp only [Val.freezeWith]; exact SameTy.agg (freezeList_sameTy o k vs)
  | _, .unit => SameTy.refl _
theorem freezeList_sameTy (o : FreezeChoice) : ∀ (k : Nat) (vs : List Val),
    ListRel SameTy vs (Val.freezeList o k vs).1
  | _, [] => .nil
  | k, v :: vs => by
    simp only [Val.freezeList]
    exact .cons (freezeWith_sameTy o k v) (freezeList_sameTy o _ vs)
end

/-! ## Bridges -/

variable {P : St → Prop}

/-- The lanes of a vector of `iN`. -/
theorem asIntLanes_eq {w : Nat} : ∀ {vs : List Val}, (∀ x ∈ vs, x.hasTy (.int w) = true) →
    ∃ xs : List (PVal w), (Val.vec vs).asIntLanes (m := M) w = pure xs ∧ xs.length = vs.length
  | [], _ => ⟨[], rfl, rfl⟩
  | v :: vs, h => by
    obtain ⟨x, rfl⟩ := Typing.int_iff.mp (h v (List.mem_cons_self ..))
    obtain ⟨xs, hxs, hl⟩ := asIntLanes_eq (vs := vs) fun y hy => h y (List.mem_cons_of_mem _ hy)
    refine ⟨x :: xs, ?_, by simp [hl]⟩
    simp only [Val.asIntLanes, List.mapM_cons, Val.asInt_int, pure_bind] at hxs ⊢
    rw [hxs, pure_bind]

/-- The pointers of a vector of pointers. -/
theorem mapM_asPtr_eq {as : AddrSpace} : ∀ {vs : List Val}, (∀ x ∈ vs, x.hasTy (.ptr as) = true) →
    ∃ ps : List PPtr, vs.mapM (Val.asPtr (m := M)) = pure ps ∧ ps.length = vs.length
  | [], _ => ⟨[], rfl, rfl⟩
  | v :: vs, h => by
    obtain ⟨p, rfl⟩ := Typing.ptr_iff.mp (h v (List.mem_cons_self ..))
    obtain ⟨ps, hps, hl⟩ := mapM_asPtr_eq (vs := vs) fun y hy => h y (List.mem_cons_of_mem _ hy)
    refine ⟨p :: ps, ?_, by simp [hl]⟩
    rw [List.mapM_cons, Val.asPtr_ptr, pure_bind, hps, pure_bind]

theorem ofLanes_hasTy {w : Nat} (xs : List (PVal w)) :
    (Val.ofLanes w xs).hasTy (.vec xs.length (.int w)) = true := by
  simp only [Val.ofLanes, Val.hasTy, List.length_map, BEq.rfl, Bool.true_and]
  exact Typing.allHaveTy_iff.mpr fun x hx => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx; simp [Val.hasTy]

/-! ## Arithmetic -/

theorem ST.binOp (op : IBinOp) (fl : IFlags) (w : Nat) {a b : Val} (ha : a.hasTy (.int w) = true)
    (hb : b.hasTy (.int w) = true) :
    ST P (Val.binOp op fl w a b : M Val) (fun v s => v.hasTy (.int w) = true ∧ P s) := by
  obtain ⟨x, rfl⟩ := Typing.int_iff.mp ha
  obtain ⟨y, rfl⟩ := Typing.int_iff.mp hb
  rw [Val.binOp_int]
  refine ST.map ?_
  unfold IBinOp.run
  split
  · exact ST.throwThe trivial
  · exact ST.pure _ fun _ h => ⟨by simp [Val.hasTy], h⟩

/-- Lane-wise integer arithmetic on two vectors of `n` lanes of `iN` gives one. -/
theorem ST.binOpVec (op : IBinOp) (fl : IFlags) (w n : Nat) {a b : Val}
    (ha : a.hasTy (.vec n (.int w)) = true) (hb : b.hasTy (.vec n (.int w)) = true) :
    ST P (Val.binOp op fl w a b : M Val) (fun v s => v.hasTy (.vec n (.int w)) = true ∧ P s) := by
  obtain ⟨as, rfl, hla, has⟩ := Typing.vec_iff.mp ha
  obtain ⟨bs, rfl, hlb, hbs⟩ := Typing.vec_iff.mp hb
  obtain ⟨xs, hxs, hlx⟩ := asIntLanes_eq has
  obtain ⟨ys, hys, hly⟩ := asIntLanes_eq hbs
  have hl : xs.length = ys.length := by omega
  simp only [Val.binOp, hxs, hys, pure_bind, hl, ↓reduceIte]
  refine ST.bind (R := fun zs s => zs.length = n ∧ P s) ?_ fun zs => ST.pure_pre fun hz =>
    ST.pure _ fun _ h => ⟨hz ▸ ofLanes_hasTy zs, h⟩
  unfold IBinOp.runLanes
  split
  · exact ST.throwThe trivial
  · exact ST.pure _ fun _ h => ⟨by simp [IBinOp.evalLanes, hl, hly, hlb], h⟩

/-- Integer arithmetic on `iN` or on `<n x iN>` (`Ty.intOrVec`) gives a value of that type. -/
theorem ST.binOpIntOrVec (op : IBinOp) (fl : IFlags) (w : Nat) (lanes : Option Nat) {a b : Val}
    (ha : a.hasTy (.intOrVec w lanes) = true) (hb : b.hasTy (.intOrVec w lanes) = true) :
    ST P (Val.binOp op fl w a b : M Val)
      (fun v s => v.hasTy (.intOrVec w lanes) = true ∧ P s) :=
  match lanes with
  | none => ST.binOp op fl w ha hb
  | some n => ST.binOpVec op fl w n ha hb

/-! ## Comparison -/

theorem ST.ptrIcmp (p : ICmpPred) (ss : Bool) (a b : PPtr) :
    ST P (IR.ptrIcmp p ss a b) (fun _ s => P s) := by
  unfold IR.ptrIcmp
  refine (ST.fixedR a).bind fun ka => (ST.fixedR b).bind fun kb => ?_
  dsimp only
  repeat' (first
    | exact ST.ub_bind _
    | exact ST.unsupported_bind _
    | exact ST.pure _ fun _ h => h
    | refine (ST.get.post fun _ _ h => h.2).bind fun _ => ?_
    | split)

theorem ST.icmpVal (p : ICmpPred) (ss : Bool) {t : Ty} (ht : t.isIntOrPtrLike = true) {a b : Val}
    (ha : a.hasTy t = true) (hb : b.hasTy t = true) :
    ST P (IR.icmpVal p ss t a b) (fun v s => v.hasTy t.boolLike = true ∧ P s) := by
  unfold IR.icmpVal
  split
  · obtain ⟨q, rfl⟩ := Typing.ptr_iff.mp ha
    obtain ⟨r, rfl⟩ := Typing.ptr_iff.mp hb
    simp only [Val.asPtr_ptr, pure_bind]
    exact (ST.ptrIcmp p ss q r).bind fun x => ST.pure _ fun _ h => ⟨by simp [Val.hasTy, Ty.boolLike], h⟩
  · rename_i n
    obtain ⟨as, rfl, hla, has⟩ := Typing.vec_iff.mp ha
    obtain ⟨bs, rfl, hlb, hbs⟩ := Typing.vec_iff.mp hb
    obtain ⟨ps, hps, hlp⟩ := mapM_asPtr_eq has
    obtain ⟨qs, hqs, hlq⟩ := mapM_asPtr_eq hbs
    simp only [Val.asVec, pure_bind, hps, hqs]
    have hl : ps.length = qs.length := by omega
    simp only [hl, ↓reduceIte]
    refine (ST.mapM_list P (fun _ v => v.hasTy (.int 1) = true) fun x _ => ?_).bind fun vs => ?_
    · exact (ST.ptrIcmp p ss _ _).bind fun _ => ST.pure _ fun _ h => ⟨by simp [Val.hasTy], h⟩
    · refine ST.pure _ fun _ ⟨hrel, h⟩ => ⟨?_, h⟩
      simp only [Ty.boolLike, Val.hasTy, Bool.and_eq_true, beq_iff_eq]
      refine ⟨by rw [← hrel.length_eq]; simp [hl, hlq, hlb], Typing.allHaveTy_iff.mpr fun v hv => ?_⟩
      obtain ⟨⟨x, y⟩, -, hxy⟩ := hrel.getElem?_rev (List.mem_iff_getElem?.mp hv).choose_spec
      exact hxy
  · rename_i w
    obtain ⟨x, rfl⟩ := Typing.int_iff.mp ha
    obtain ⟨y, rfl⟩ := Typing.int_iff.mp hb
    rw [Val.icmp_int]
    exact ST.pure _ fun _ h => ⟨by simp [Val.hasTy, Ty.boolLike], h⟩
  · rename_i n w
    obtain ⟨as, rfl, hla, has⟩ := Typing.vec_iff.mp ha
    obtain ⟨bs, rfl, hlb, hbs⟩ := Typing.vec_iff.mp hb
    obtain ⟨xs, hxs, hlx⟩ := asIntLanes_eq has
    obtain ⟨ys, hys, hly⟩ := asIntLanes_eq hbs
    simp only [Val.icmp, hxs, hys, pure_bind]
    have hl : xs.length = ys.length := by omega
    simp only [hl, ↓reduceIte]
    refine ST.pure _ fun _ h => ⟨?_, h⟩
    have := ofLanes_hasTy (ICmpPred.evalLanes p ss xs ys)
    simp only [ICmpPred.evalLanes, List.length_zipWith, hl, Nat.min_self] at this
    simpa [Ty.boolLike, hly, hlb, ICmpPred.evalLanes] using this
  · rename_i hne1 hne2 hne3
    exfalso
    cases t <;> simp_all [Ty.isIntOrPtrLike, Ty.sized, Ty.scalarOf]

/-! ## Conversions -/

/-- The lanes `bitcast` reinterprets, for the types it accepts. -/
theorem bitLanes_of_castBits {t : Ty} {a : Nat} (h : t.castBits? = some a) :
    ∃ k w, t.bitLanes = some (k, w) ∧ ∀ v, v.hasTy t = true →
      ∃ lanes : List (PVal w), Val.bitLanes w v = pure lanes := by
  cases t with
  | int w => exact ⟨1, w, rfl, fun v hv => by
      obtain ⟨x, rfl⟩ := Typing.int_iff.mp hv; exact ⟨[x], by simp [Val.bitLanes]⟩⟩
  | fp f => exact ⟨1, f.width, rfl, fun v hv => by
      obtain ⟨x, rfl⟩ := Typing.fp_iff.mp hv; exact ⟨[x], by simp [Val.bitLanes]⟩⟩
  | vec n e =>
    cases e with
    | int w => exact ⟨n, w, rfl, fun v hv => by
        obtain ⟨vs, rfl, -, hvs⟩ := Typing.vec_iff.mp hv
        obtain ⟨xs, hxs, -⟩ := asIntLanes_eq hvs
        exact ⟨xs, by simpa [Val.bitLanes, Val.asIntLanes] using hxs⟩⟩
    | fp f => exact ⟨n, f.width, rfl, fun v hv => by
        obtain ⟨vs, rfl, -, hvs⟩ := Typing.vec_iff.mp hv
        obtain ⟨xs, hxs, -⟩ := asIntLanes_eq (w := f.width) fun x hx => by
          obtain ⟨y, rfl⟩ := Typing.fp_iff.mp (hvs x hx); simp [Val.hasTy]
        exact ⟨xs, by simpa [Val.bitLanes, Val.asIntLanes] using hxs⟩⟩
    | _ => simp [Ty.castBits?] at h
  | _ => simp [Ty.castBits?] at h

/-- The lanes of the result type of a `bitcast` give a value of that type. -/
theorem bitcast_result {d : Ty} {k b : Nat} (hd : d.bitLanes = some (k, b))
    (out : List (PVal b)) (hout : out.length = k) :
    (match d with
      | .vec .. => (pure (Val.vec (out.map (Val.int b))) : M Val)
      | _ => match out with
        | [x] => pure (Val.int b x)
        | _ => throwIllFormed "bitcast: lane count") = pure (match d with
          | .vec .. => Val.vec (out.map (Val.int b))
          | _ => Val.int b (out.headD .poison)) ∧
    (match d with
      | .vec .. => Val.vec (out.map (Val.int b))
      | _ => Val.int b (out.headD .poison)).hasTy d = true := by
  cases d with
  | int w =>
    simp only [Ty.bitLanes, Option.some.injEq, Prod.mk.injEq] at hd
    obtain ⟨rfl, rfl⟩ := hd
    match out, hout with
    | [x], _ => simp [Val.hasTy]
  | fp f =>
    simp only [Ty.bitLanes, Option.some.injEq, Prod.mk.injEq] at hd
    obtain ⟨rfl, rfl⟩ := hd
    match out, hout with
    | [x], _ => simp [Val.hasTy]
  | vec n e =>
    refine ⟨rfl, ?_⟩
    cases e with
    | int w =>
      simp only [Ty.bitLanes, Option.some.injEq, Prod.mk.injEq] at hd
      obtain ⟨rfl, rfl⟩ := hd
      simp only [Val.hasTy, List.length_map, hout, BEq.rfl, Bool.true_and]
      exact Typing.allHaveTy_iff.mpr fun x hx => by
        obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx; simp [Val.hasTy]
    | fp f =>
      simp only [Ty.bitLanes, Option.some.injEq, Prod.mk.injEq] at hd
      obtain ⟨rfl, rfl⟩ := hd
      simp only [Val.hasTy, List.length_map, hout, BEq.rfl, Bool.true_and]
      exact Typing.allHaveTy_iff.mpr fun x hx => by
        obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx; simp [Val.hasTy]
    | _ => simp [Ty.bitLanes] at hd
  | _ => simp [Ty.bitLanes] at hd

theorem ST.bitcastLanesVal {fl : CastFlags} {src dst : Ty} (hok : bitcastOk fl src dst = true)
    (hs : ∀ a, src ≠ .byte a) (hd : ∀ b, dst ≠ .byte b) {v : Val} (hv : v.hasTy src = true) :
    ST P (IR.bitcastLanesVal src dst v) (fun v' s => v'.hasTy dst = true ∧ P s) := by
  unfold IR.bitcastLanesVal
  split
  · obtain ⟨q, rfl⟩ := Typing.ptr_iff.mp hv
    exact ST.pure _ fun _ h => ⟨rfl, h⟩
  · simp only [bitcastOk, bitcastByteOk, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨h1, h2⟩ := hok.2
    subst h1 h2
    exact ST.pure _ fun _ h => ⟨hv, h⟩
  · rename_i hne1 hne2
    have hcb : ∃ a, src.castBits? = some a ∧ dst.castBits? = some a := by
      have key : ∀ (A B : Option Nat), (match A, B with
          | some a, some b => a == b
          | _, _ => Bool.false) = true → ∃ a, A = some a ∧ B = some a := by
        intro A B; cases A <;> cases B <;> simp <;> exact fun h => h.symm
      simp only [bitcastOk, Bool.and_eq_true] at hok
      obtain ⟨-, h⟩ := hok
      have hb : bitcastByteOk src dst = Bool.false := by
        cases src <;> cases dst <;>
          first | rfl | exact absurd rfl (hs _) | exact absurd rfl (hd _)
      rw [hb, Bool.false_or] at h
      cases src <;> cases dst <;> (try dsimp only at h)
      all_goals first
        | exact key _ _ h
        | exact (hne1 _ _ rfl rfl).elim
        | skip
    obtain ⟨a, ha, hb⟩ := hcb
    obtain ⟨_, wa, hsa, hlanes⟩ := bitLanes_of_castBits ha
    obtain ⟨k, wb, hdb, -⟩ := bitLanes_of_castBits hb
    obtain ⟨lanes, hl⟩ := hlanes v hv
    simp only [hsa, hdb, hl, pure_bind]
    cases dst with
    | vec n e =>
      exact ST.pure _ fun _ h => ⟨(bitcast_result hdb _ (by simp)).2, h⟩
    | int w =>
      simp only [Ty.bitLanes, Option.some.injEq, Prod.mk.injEq] at hdb
      obtain ⟨rfl, rfl⟩ := hdb
      simp only [List.range_one, List.map_cons, List.map_nil]
      exact ST.pure _ fun _ h => ⟨by simp [Val.hasTy], h⟩
    | fp f =>
      simp only [Ty.bitLanes, Option.some.injEq, Prod.mk.injEq] at hdb
      obtain ⟨rfl, rfl⟩ := hdb
      simp only [List.range_one, List.map_cons, List.map_nil]
      exact ST.pure _ fun _ h => ⟨by simp [Val.hasTy], h⟩
    | _ => simp [Ty.bitLanes] at hdb

/-- `ptrtoint`'s exposure of a pointer (`StG.expose`: its block escapes, the environment holds it),
for an assertion that exposures keep. -/
theorem ST.modify_expose (hexp : ∀ s q, P s → P (s.expose q)) (q : Ptr) :
    ST P (_root_.modify (·.expose q) : M Unit) (fun _ s => P s) :=
  ST.modify fun s hs => hexp s q hs

/-- An exposure through the record request `expose` (`IR.exposeR`: `ptrtoint`'s, and the
escape of the fragments `bitextract` and `bitinsert` resolve): at `Mem` it is
`StG.expose` (`exposeR_mem`). -/
theorem ST.exposeR (hexp : ∀ s q, P s → P (s.expose q)) (q : Ptr) :
    ST P (IR.exposeR q : M Unit) (fun _ s => P s) := by
  rw [exposeR_mem]; exact ST.modify_expose hexp q

/-! ### Values of a byte type -/

/-- A byte read as an integer reads it (`Byte.resolveR`): a record read at most. -/
theorem ST.byteResolveR (b : Byte) : ST P (b.resolveR : M Byte) (fun _ s => P s) := by
  cases b with
  | frag p i as =>
    simp only [Byte.resolveR]; exact (ST.fixedOf _).bind fun _ => ST.pure _ fun _ h => h
  | bits v pm => simp only [Byte.resolveR]; exact ST.pure _ fun _ h => h
  | unspec => simp only [Byte.resolveR]; exact ST.pure _ fun _ h => h

/-- `Bytes.resolveR` keeps the length. -/
theorem ST.bytesResolveR (bs : List Byte) :
    ST P (Bytes.resolveR bs : M (List Byte)) (fun rs s => rs.length = bs.length ∧ P s) :=
  (ST.mapM_list P (fun _ _ => True) fun b _ =>
    (ST.byteResolveR b).post fun _ _ h => ⟨trivial, h⟩).post
    fun _ _ ⟨hl, h⟩ => ⟨hl.length_eq.symm, h⟩

/-- **A value of type `t` from the bits of a byte value** (`Bytes.castR`) has type `t`, given bytes
of its size at a byte type. -/
theorem ST.bytesCastR (t : Ty) (bs : List Byte) (hb : ∀ w, t = .byte w → bs.length = (w + 7) / 8) :
    ST P (Bytes.castR t bs : M Val) (fun v s => v.hasTy t = true ∧ P s) := by
  cases t with
  | byte w =>
    simp only [Bytes.castR]
    exact ST.pure _ fun _ h => ⟨by simp [Val.hasTy, hb w rfl], h⟩
  | int w =>
    simp only [Bytes.castR]
    split
    · refine (ST.get.post fun _ _ h => h.2).bind fun _ => ?_
      split
      · exact ST.unsupported_bind _
      refine (ST.bytesResolveR bs).bind fun _ => ?_
      split
      · exact ST.unsupported _
      · exact ST.pure _ fun _ ⟨_, h⟩ => ⟨by simp [Val.hasTy], h⟩
    · exact ST.pure _ fun _ h => ⟨by simp [Val.hasTy], h⟩
  | fp f =>
    simp only [Bytes.castR]
    split
    · refine (ST.get.post fun _ _ h => h.2).bind fun _ => ?_
      split
      · exact ST.unsupported_bind _
      refine (ST.bytesResolveR bs).bind fun _ => ?_
      split
      · exact ST.unsupported _
      · exact ST.pure _ fun _ ⟨_, h⟩ => ⟨by simp [Val.hasTy], h⟩
    · exact ST.pure _ fun _ h => ⟨by simp [Val.hasTy], h⟩
  | ptr as =>
    simp only [Bytes.castR]
    split
    · split
      · exact ST.pure _ fun _ h => ⟨rfl, h⟩
      · refine (ST.get.post fun _ _ h => h.2).bind fun _ => ?_
        split
        · exact ST.unsupported_bind _
        refine (ST.bytesResolveR bs).bind fun rs => ?_
        split
        · exact ST.unsupported _
        · split <;> exact ST.pure _ fun _ ⟨_, h⟩ => ⟨rfl, h⟩
    · exact ST.pure _ fun _ h => ⟨rfl, h⟩
  | void | vec _ _ | arr _ _ | struct _ _ => simp only [Bytes.castR]; exact ST.unsupported _

/-- **`bitcast`** gives a value of the destination type. -/
theorem ST.bitcastVal {fl : CastFlags} {src dst : Ty} (hok : bitcastOk fl src dst = true) {v : Val}
    (hv : v.hasTy src = true) :
    ST P (IR.bitcastVal src dst v) (fun v' s => v'.hasTy dst = true ∧ P s) := by
  by_cases hs : ∃ a, src = .byte a
  · obtain ⟨a, rfl⟩ := hs
    obtain ⟨bs, rfl, hl⟩ := Typing.byte_iff.mp hv
    cases dst with
    | byte b =>
      have hab : a = b := by
        simp only [bitcastOk, bitcastByteOk, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
          Ty.castBits?] at hok
        rcases hok.2 with h | h
        · exact h
        · simp at h
      subst hab
      simp only [IR.bitcastVal]
      exact ST.pure _ fun _ h => ⟨hv, h⟩
    | vec n e => simp only [IR.bitcastVal]; exact ST.unsupported _
    | void | arr _ _ | struct _ _ =>
      simp [bitcastOk, bitcastByteOk, Ty.sized, Ty.castBits?] at hok
    | int _ | fp _ | ptr _ =>
      simp only [IR.bitcastVal, Val.asBytes_byte, pure_bind]
      exact ST.bytesCastR _ bs fun _ h => by cases h
  · have hs' : ∀ a, src ≠ .byte a := fun a h => hs ⟨a, h⟩
    by_cases hd : ∃ b, dst = .byte b
    · obtain ⟨b, rfl⟩ := hd
      cases src with
      | byte a => exact absurd rfl (hs' a)
      | vec n e => simp only [IR.bitcastVal]; exact ST.unsupported _
      | void | arr _ _ | struct _ _ =>
        simp [bitcastOk, bitcastByteOk, Ty.sized, Ty.castBits?] at hok
      | int _ | fp _ | ptr _ =>
        simp only [bitcastOk, Bool.and_eq_true] at hok
        obtain ⟨-, hok⟩ := hok
        simp only [bitcastByteOk, Ty.castBits?, beq_iff_eq, Option.some.injEq, Bool.or_eq_true,
          Bool.false_eq_true, or_false] at hok
        simp only [IR.bitcastVal]
        refine ST.pure _ fun _ h => ⟨?_, h⟩
        simp only [Val.hasTy, length_encode, beq_iff_eq, Ty.storeSize, Ty.layout,
          Layout.storeSize]
        omega
    · have hd' : ∀ b, dst ≠ .byte b := fun b h => hd ⟨b, h⟩
      have he : (IR.bitcastVal src dst v : M Val) = IR.bitcastLanesVal src dst v := by
        cases src <;> cases dst <;>
          first | rfl | exact absurd rfl (hs' _) | exact absurd rfl (hd' _)
      rw [he]
      exact ST.bitcastLanesVal hok hs' hd' hv

/-- **`bitextract`** gives a value of its type, for any assertion: it reads records and changes no
state. -/
theorem ST.bitextractVal {t : Ty} {w : Nat} {src off : Val}
    (hs : src.hasTy (.byte w) = true) (ho : off.hasTy (.int 32) = true) :
    ST P (IR.bitextractVal t src off) (fun v s => v.hasTy t = true ∧ P s) := by
  obtain ⟨bs, rfl, hl⟩ := Typing.byte_iff.mp hs
  obtain ⟨x, rfl⟩ := Typing.int_iff.mp ho
  unfold IR.bitextractVal
  simp only [Val.asBytes_byte, Val.asInt_int, pure_bind]
  cases x with
  | poison => exact ST.pure _ fun _ h => ⟨Val.poisonOf_hasTy t, h⟩
  | val o =>
    dsimp only
    split
    · exact ST.pure _ fun _ h => ⟨Val.poisonOf_hasTy t, h⟩
    · rename_i hlt
      split
      · rename_i hal
        refine ST.bytesCastR t _ fun w' ht => ?_
        subst ht
        simp only [Bool.and_eq_true, beq_iff_eq, Ty.bits_byte] at hal hlt
        simp only [List.length_take, List.length_drop, Ty.bits_byte]
        omega
      · repeat' (first
          | exact ST.unsupported _
          | exact (ST.bytesCastR _ _ fun w' ht => by cases ht; simp [Ty.bits_byte]).pre fun _ h => h.2
          | refine (ST.bytesResolveR _).bind fun rs => ?_
          | refine (ST.get.post fun _ _ h => h.2).bind fun _ => ?_
          | (dsimp only)
          | split)

/-- **`bitinsert`** gives a value of its byte type, for any assertion: it changes no state. -/
theorem ST.bitinsertVal {t : Ty} {w : Nat}
    {base v off : Val} (hb : base.hasTy (.byte w) = true) (ho : off.hasTy (.int 32) = true) :
    ST P (IR.bitinsertVal (.byte w) t base v off) (fun r s => r.hasTy (.byte w) = true ∧ P s) := by
  obtain ⟨bs, rfl, hl⟩ := Typing.byte_iff.mp hb
  obtain ⟨x, rfl⟩ := Typing.int_iff.mp ho
  unfold IR.bitinsertVal
  simp only [Val.asBytes_byte, Val.asInt_int, pure_bind]
  have hes : (encode t v).length = (t.bits + 7) / 8 := length_encode t v
  cases x with
  | poison => exact ST.pure _ fun _ h => ⟨Val.poisonOf_hasTy _, h⟩
  | val o =>
    dsimp only
    split
    · exact ST.pure _ fun _ h => ⟨Val.poisonOf_hasTy _, h⟩
    · rename_i hlt
      split
      · rename_i hal
        refine ST.pure _ fun _ h => ⟨?_, h⟩
        simp only [Bool.and_eq_true, beq_iff_eq] at hal
        simp only [Val.hasTy, List.length_append, List.length_take, List.length_drop, hes,
          beq_iff_eq]
        omega
      · split
        · exact ST.unsupported _
        · refine ST.pure _ fun _ h => ⟨?_, h⟩
          simp only [Val.hasTy, List.length_append, List.length_take, List.length_drop,
            Bytes.length_insertRaw, beq_iff_eq]
          omega

/-- The source and destination types of a legal non-`bitcast` conversion. -/
theorem castOk_cases {op : CastOp} {fl : CastFlags} {src dst : Ty} (hop : op ≠ .bitcast)
    (h : op.ok fl src dst = true) :
    op.scalarOk fl src dst = true ∨
      ∃ n a b, src = .vec n a ∧ dst = .vec n b ∧ op.scalarOk fl a b = true := by
  unfold CastOp.ok at h
  split at h
  · exact absurd rfl hop
  · rename_i n a k b _
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, -⟩, h⟩ := h
    exact Or.inr ⟨n, a, b, rfl, rfl, h⟩
  · exact Or.inl h

theorem scalarOk_cases {op : CastOp} {fl : CastFlags} {a b : Ty} (h : op.scalarOk fl a b = true) :
    (∃ x y, a = .int x ∧ b = .int y ∧ (op = .trunc ∨ op = .zext ∨ op = .sext)) ∨
    (∃ y, a = .ptr ∧ b = .int y ∧ (op = .ptrtoint ∨ op = .ptrtoaddr)) ∨
    (∃ x s, a = .int x ∧ b = .ptr s ∧ op = .inttoptr) ∨
    (∃ s s', a = .ptr s ∧ b = .ptr s' ∧ op = .addrspacecast) := by
  unfold CastOp.scalarOk at h
  split at h
  · rename_i x y
    left; refine ⟨x, y, rfl, rfl, ?_⟩
    cases op <;> simp_all
  · rename_i y
    right; left; refine ⟨y, rfl, rfl, ?_⟩
    cases op <;> simp_all
  · rename_i x s
    right; right; left; refine ⟨x, s, rfl, rfl, ?_⟩
    cases op <;> simp_all
  · rename_i s s'
    right; right; right; refine ⟨s, s', rfl, rfl, ?_⟩
    cases op <;> simp_all
  · cases h

/-- Close the exposure step of `ptrtoint` (`StG.expose`, or `unsupported`). -/
macro "expose_tac" : tactic => `(tactic| repeat' (first
  | exact ST.unsupported_bind _
  | exact ST.unsupported _
  | exact ST.modify_expose (by assumption) _
  | exact ST.exposeR (by assumption) _
  | exact ST.pure _ fun _ h => h
  | refine (ST.getMem.post fun _ _ h => h.2).bind fun _ => ?_
  | refine (ST.get.post fun _ _ h => h.2).bind fun _ => ?_
  | refine (ST.fixedOf _).bind fun _ => ?_
  | split))

/-- Close the null check of `addrspacecast` (`unsupported` for another space's null pointer). -/
macro "nullcast_tac" : tactic => `(tactic| repeat' (first
  | exact ST.unsupported _
  | exact ST.pure _ fun _ h => h
  | split))

/-- `ptrtoint` and `ptrtoaddr` of a pointer (`ST.castVal_of`'s case that exposes it). -/
theorem ST.castVal_ptrToInt (hesc : ∀ s q, P s → P (s.expose q)) {op : CastOp}
    {fl : CastFlags} {y : Nat} (hop : op = .ptrtoint ∨ op = .ptrtoaddr) {v : Val}
    (hv : v.hasTy .ptr = true) :
    ST P (IR.castVal op fl .ptr (.int y) v) (fun v' s => v'.hasTy (.int y) = true ∧ P s) := by
  obtain ⟨q, rfl⟩ := Typing.ptr_iff.mp hv
  rcases hop with rfl | rfl <;>
    (unfold IR.castVal; dsimp only; simp only [Val.asPtr_ptr, pure_bind]
     refine ST.bind (R := fun _ s => P s) ?_ fun _ => ?_
     · expose_tac
     · exact (ST.toIntR _ _).bind fun _ => ST.pure _ fun _ h => ⟨by simp [Val.hasTy], h⟩)

/-- `ptrtoint` and `ptrtoaddr` of a vector of pointers, lane by lane (`ST.castVal_of`'s case that
exposes them). -/
theorem ST.castVal_ptrToIntVec (hesc : ∀ s q, P s → P (s.expose q)) {op : CastOp}
    {fl : CastFlags} {n y : Nat} (hop : op = .ptrtoint ∨ op = .ptrtoaddr) {vs : List Val}
    (hlen : vs.length = n) (hvs : ∀ x ∈ vs, x.hasTy .ptr = true) :
    ST P (IR.castVal op fl (.vec n .ptr) (.vec n (.int y)) (.vec vs))
      (fun v' s => v'.hasTy (.vec n (.int y)) = true ∧ P s) := by
  obtain ⟨ps, hps, hlp⟩ := mapM_asPtr_eq hvs
  rcases hop with rfl | rfl <;>
    (unfold IR.castVal; dsimp only; simp only [Val.asVec, pure_bind, hps]
     refine ST.bind (R := fun _ s => P s) ?_ fun _ => ?_
     · refine ST.forIn_list (fun _ s => P s) fun p _ _ => ?_
       refine ST.bind (R := fun _ s => P s) ?_ fun _ => ST.pure _ fun _ h => h
       expose_tac
     · refine (ST.mapM_list (fun s => P s) (fun _ _ => True) fun p _ =>
         (ST.toIntR _ p).post fun _ _ h => ⟨trivial, h⟩).bind fun xs =>
           ST.pure _ fun _ ⟨hxs, h⟩ => ⟨?_, h⟩
       simp only [Val.hasTy, List.length_map, ← hxs.length_eq, hlp, hlen, BEq.rfl,
         Bool.true_and]
       exact Typing.allHaveTy_iff.mpr fun x hx => by
         obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx; simp [Val.hasTy])

/-- **A conversion** of a value of its source type gives a value of its destination type, for any
assertion that exposures keep (`ptrtoint` exposes its pointer, `StG.expose`). -/
theorem ST.castVal_of (hesc : ∀ s q, P s → P (s.expose q)) {op : CastOp}
    {fl : CastFlags} {src dst : Ty} (hok : op.ok fl src dst = true) {v : Val}
    (hv : v.hasTy src = true) :
    ST P (IR.castVal op fl src dst v) (fun v' s => v'.hasTy dst = true ∧ P s) := by
  by_cases hbc : op = .bitcast
  · subst hbc
    exact ST.bitcastVal (by simpa [CastOp.ok] using hok) hv
  rcases castOk_cases hbc hok with h | ⟨k, a, b, rfl, rfl, h⟩
  · rcases scalarOk_cases h with ⟨x, y, rfl, rfl, hop⟩ | ⟨y, rfl, rfl, hop⟩ | ⟨x, s, rfl, rfl, hop⟩ |
      ⟨s, s', rfl, rfl, hop⟩
    · obtain ⟨z, rfl⟩ := Typing.int_iff.mp hv
      rcases hop with rfl | rfl | rfl <;>
        exact (by
          unfold IR.castVal; dsimp only; rw [Val.cast_int]
          exact ST.pure _ fun _ h => ⟨by simp [Val.hasTy], h⟩)
    · exact ST.castVal_ptrToInt hesc hop hv
    · obtain ⟨z, rfl⟩ := Typing.int_iff.mp hv
      subst hop
      unfold IR.castVal; dsimp only
      simp only [Val.asInt_int, pure_bind]
      exact (ST.stampR _).bind fun _ => ST.pure _ fun _ h => ⟨rfl, h⟩
    · obtain ⟨q, rfl⟩ := Typing.ptr_iff.mp hv
      subst hop
      unfold IR.castVal; dsimp only
      simp only [Val.asPtr_ptr, pure_bind]
      refine ST.bind (R := fun _ s => P s) ?_ fun _ => ?_
      · nullcast_tac
      · exact (ST.castR _ _).bind fun _ => ST.pure _ fun _ h => ⟨rfl, h⟩
  · obtain ⟨vs, rfl, hlen, hvs⟩ := Typing.vec_iff.mp hv
    rcases scalarOk_cases h with ⟨x, y, rfl, rfl, hop⟩ | ⟨y, rfl, rfl, hop⟩ | ⟨x, s, rfl, rfl, hop⟩ |
      ⟨s, s', rfl, rfl, hop⟩
    · obtain ⟨xs, hxs, hlx⟩ := asIntLanes_eq hvs
      have hres : ∀ op' : CastOp, (Val.ofLanes y (op'.evalLanes fl y xs)).hasTy (.vec k (.int y)) = true :=
        fun op' => by
          have := ofLanes_hasTy (op'.evalLanes fl y xs)
          simpa [CastOp.evalLanes, hlx, hlen] using this
      rcases hop with rfl | rfl | rfl <;>
        exact (by
          unfold IR.castVal; dsimp only
          simp only [Val.cast, hxs, pure_bind]
          exact ST.pure _ fun _ h => ⟨hres _, h⟩)
    · exact ST.castVal_ptrToIntVec hesc hop hlen hvs
    · obtain ⟨xs, hxs, hlx⟩ := asIntLanes_eq hvs
      subst hop
      unfold IR.castVal; dsimp only
      simp only [hxs, pure_bind]
      refine (ST.mapM_list (fun s => P s) (fun _ _ => True) fun p _ =>
        (ST.stampR _).post fun _ _ h => ⟨trivial, h⟩).bind fun ps =>
          ST.pure _ fun _ ⟨hps, h⟩ => ⟨?_, h⟩
      simp only [Val.hasTy, List.length_map, ← hps.length_eq, hlx, hlen, BEq.rfl, Bool.true_and]
      exact Typing.allHaveTy_iff.mpr fun x hx => by
        obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx; rfl
    · obtain ⟨ps, hps, hlp⟩ := mapM_asPtr_eq hvs
      subst hop
      unfold IR.castVal; dsimp only
      simp only [Val.asVec, pure_bind, hps]
      refine ST.bind (R := fun _ s => P s) ?_ fun _ => ?_
      · refine ST.forIn_list (fun _ s => P s) fun p _ _ => ?_
        refine ST.bind (R := fun _ s => P s) ?_ fun _ => ST.pure _ fun _ h => h
        nullcast_tac
      refine (ST.mapM_list (fun s => P s) (fun _ _ => True) fun p _ =>
        (ST.castR _ _).post fun _ _ h => ⟨trivial, h⟩).bind fun xs =>
          ST.pure _ fun _ ⟨hxs, h⟩ => ⟨?_, h⟩
      simp only [Val.hasTy, List.length_map, ← hxs.length_eq, hlp, hlen, BEq.rfl, Bool.true_and]
      exact Typing.allHaveTy_iff.mpr fun x hx => by
        obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx; rfl

theorem ST.castVal {mod : Module} {n : Nat} {op : CastOp} {fl : CastFlags} {src dst : Ty}
    (hok : op.ok fl src dst = true) {v : Val} (hv : v.hasTy src = true) :
    ST (Inv mod n) (IR.castVal op fl src dst v) (fun v' s => v'.hasTy dst = true ∧ Inv mod n s) :=
  ST.castVal_of (P := Inv mod n) (fun _ q h => h.expose q) hok hv

/-! ## Select and freeze -/

theorem ST.select1 {t : Ty} {c a b : Val} (hc : c.hasTy (.int 1) = true) (ha : a.hasTy t = true)
    (hb : b.hasTy t = true) :
    ST P (Val.select1 t c a b : M Val) (fun v s => v.hasTy t = true ∧ P s) := by
  obtain ⟨x, rfl⟩ := Typing.int_iff.mp hc
  unfold Val.select1
  rw [Val.asInt_int, pure_bind]
  refine ST.pure _ fun _ h => ⟨?_, h⟩
  unfold PVal.selectWith
  split
  · exact Val.poisonOf_hasTy t
  · split <;> assumption

theorem ST.select {ct t : Ty} (hshape : (t.sized && (ct == .int 1 || ct == t.boolLike)) = true)
    {c a b : Val} (hc : c.hasTy ct = true) (ha : a.hasTy t = true) (hb : b.hasTy t = true) :
    ST P (Val.select t c a b : M Val) (fun v s => v.hasTy t = true ∧ P s) := by
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hshape
  obtain ⟨-, hct⟩ := hshape
  have hscalar : c.hasTy (.int 1) = true → ST P (Val.select t c a b : M Val)
      (fun v s => v.hasTy t = true ∧ P s) := fun hc1 => by
    obtain ⟨x, rfl⟩ := Typing.int_iff.mp hc1
    exact ST.select1 hc1 ha hb
  rcases hct with rfl | rfl
  · exact hscalar hc
  · cases t with
    | vec n e =>
      obtain ⟨cs, rfl, hlc, hcs⟩ := Typing.vec_iff.mp hc
      obtain ⟨as, rfl, hla, has⟩ := Typing.vec_iff.mp ha
      obtain ⟨bs, rfl, hlb, hbs⟩ := Typing.vec_iff.mp hb
      unfold Val.select
      simp only [Val.asVec, pure_bind]
      rw [ite_eq_left (show cs.length = as.length ∧ as.length = bs.length from ⟨by omega, by omega⟩)]
      refine ST.map ((ST.mapM_list P (fun _ v => v.hasTy e = true) fun x hx => ?_).post
        fun vs s ⟨hrel, h⟩ => ⟨?_, h⟩)
      · obtain ⟨c', a', b'⟩ := x
        have hz := List.of_mem_zip hx
        have hz' := List.of_mem_zip hz.2
        exact ST.select1 (hcs c' hz.1) (has a' hz'.1) (hbs b' hz'.2)
      · simp only [Val.hasTy, Bool.and_eq_true, beq_iff_eq]
        refine ⟨by rw [← hrel.length_eq]; simp; omega, Typing.allHaveTy_iff.mpr fun v hv => ?_⟩
        obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hv
        obtain ⟨_, -, h⟩ := hrel.getElem?_rev hi
        exact h
    | _ => exact hscalar hc

theorem ST.chooseInts {mod : Module} {n : Nat} :
    ∀ k : Nat, ST (Inv mod n) (IR.chooseInts k) (fun _ s => Inv mod n s)
  | 0 => ST.pure _ fun _ h => h
  | k + 1 => by
    unfold IR.chooseInts
    refine (ST.chooseInt.post fun _ s ⟨s₀, h, hs⟩ => hs ▸ h.bump _).bind fun _ => ?_
    exact (ST.chooseInts k).bind fun _ => ST.pure _ fun _ h => h

theorem ST.freezeVal {mod : Module} {n : Nat} {v : Val} :
    ST (Inv mod n) (IR.freezeVal v) (fun v' s => SameTy v v' ∧ Inv mod n s) := by
  unfold IR.freezeVal
  exact (ST.chooseInts _).bind fun _ => ST.pure _ fun _ h => ⟨freezeWith_sameTy _ _ _, h⟩

/-! ## Aggregates -/

/-- A field of a typed aggregate exists and has the field's type. -/
theorem field_typed {v : Val} {t tf : Ty} {i : Nat} (hv : v.hasTy t = true)
    (hf : t.field? i = some tf) :
    ∃ vs e, v = .agg vs ∧ vs[i]? = some e ∧ e.hasTy tf = true := by
  cases t with
  | struct p fs =>
    obtain ⟨vs, rfl, hvs⟩ := Typing.struct_iff.mp hv
    simp only [Ty.field?] at hf
    obtain ⟨hl, hty⟩ := Typing.haveTys_iff.mp hvs
    have hi : i < vs.length := by rw [hl]; exact (List.getElem?_eq_some_iff.mp hf).1
    exact ⟨vs, vs[i], rfl, List.getElem?_eq_getElem hi, hty i _ tf (List.getElem?_eq_getElem hi) hf⟩
  | arr n t0 =>
    obtain ⟨vs, rfl, hl, hvs⟩ := Typing.arr_iff.mp hv
    simp only [Ty.field?] at hf
    split at hf
    · cases hf
      have hi : i < vs.length := by omega
      exact ⟨vs, vs[i], rfl, List.getElem?_eq_getElem hi, hvs _ (List.getElem_mem hi)⟩
    · cases hf
  | _ => simp [Ty.field?] at hf

/-- Replacing a field of a typed aggregate by a value of the field's type keeps the type. -/
theorem set_field_typed {vs : List Val} {t tf : Ty} {i : Nat} (hv : (Val.agg vs).hasTy t = true)
    (hf : t.field? i = some tf) {x : Val} (hx : x.hasTy tf = true) :
    (Val.agg (vs.set i x)).hasTy t = true := by
  cases t with
  | struct p fs =>
    simp only [Val.hasTy] at hv ⊢
    simp only [Ty.field?] at hf
    obtain ⟨hl, hty⟩ := Typing.haveTys_iff.mp hv
    refine Typing.haveTys_iff.mpr ⟨by simp [hl], fun j v t' h1 h2 => ?_⟩
    rw [List.getElem?_set] at h1
    split at h1
    · rename_i hj; subst hj
      split at h1
      · cases h1; rw [hf] at h2; cases h2; exact hx
      · cases h1
    · exact hty j v t' h1 h2
  | arr n t0 =>
    obtain ⟨vs', hvs', hl, hall⟩ := Typing.arr_iff.mp hv
    cases hvs'
    simp only [Ty.field?] at hf
    split at hf
    · cases hf
      refine Typing.arr_iff.mpr ⟨_, rfl, by simp [hl], fun y hy => ?_⟩
      rcases List.mem_or_eq_of_mem_set hy with h | h
      · exact hall y h
      · subst h; exact hx
    · cases hf
  | _ => simp [Ty.field?] at hf

theorem ST.extractValue :
    ∀ (is : List Nat) {v : Val} {t t' : Ty}, v.hasTy t = true → t.path? is = some t' →
      ST P (Val.extractValue v is : M Val) (fun r s => r.hasTy t' = true ∧ P s)
  | [], v, t, t', hv, hp => by
    simp only [Ty.path?, Option.some.injEq] at hp; subst hp
    exact ST.pure _ fun _ h => ⟨hv, h⟩
  | i :: is, v, t, t', hv, hp => by
    simp only [Ty.path?, Option.bind_eq_some_iff] at hp
    obtain ⟨tf, hf, hp⟩ := hp
    obtain ⟨vs, e, rfl, he, het⟩ := field_typed hv hf
    unfold Val.extractValue
    simp only [Val.asAgg, pure_bind, he]
    exact ST.extractValue is het hp

theorem ST.insertValue :
    ∀ (is : List Nat) {v e : Val} {t t' : Ty}, v.hasTy t = true → t.path? is = some t' →
      e.hasTy t' = true → ST P (Val.insertValue v e is : M Val) (fun r s => r.hasTy t = true ∧ P s)
  | [], v, e, t, t', hv, hp, he => by
    simp only [Ty.path?, Option.some.injEq] at hp; subst hp
    exact ST.pure _ fun _ h => ⟨he, h⟩
  | i :: is, v, e, t, t', hv, hp, he => by
    simp only [Ty.path?, Option.bind_eq_some_iff] at hp
    obtain ⟨tf, hf, hp⟩ := hp
    obtain ⟨vs, c, rfl, hc, hct⟩ := field_typed hv hf
    unfold Val.insertValue
    simp only [Val.asAgg, pure_bind, hc]
    refine (ST.insertValue is hct hp he).bind fun x => ?_
    exact ST.pure _ fun _ ⟨hx, h⟩ => ⟨set_field_typed hv hf hx, h⟩

/-! ## Vector elements -/

theorem ST.extractElement {vt : Ty} {w : Nat} {v idx : Val} (hvec : vt.isVec = true)
    (hv : v.hasTy vt = true) (hi : idx.hasTy (.int w) = true) :
    ST P (Val.extractElement vt w v idx : M Val) (fun r s => r.hasTy vt.vecElt = true ∧ P s) := by
  cases vt with
  | vec n e =>
    obtain ⟨vs, rfl, -, hvs⟩ := Typing.vec_iff.mp hv
    obtain ⟨x, rfl⟩ := Typing.int_iff.mp hi
    unfold Val.extractElement
    simp only [Val.asVec, Val.asInt_int, pure_bind]
    refine ST.pure _ fun _ h => ⟨?_, h⟩
    unfold Val.extractLane
    split
    · rename_i j
      cases hj : vs[j.toNat]? with
      | none => exact Val.poisonOf_hasTy _
      | some y => exact hvs y (List.mem_of_getElem? hj)
    · exact Val.poisonOf_hasTy _
  | _ => simp [Ty.isVec] at hvec

theorem ST.insertElement {vt : Ty} {w : Nat} {v e idx : Val} (hvec : vt.isVec = true)
    (hv : v.hasTy vt = true) (he : e.hasTy vt.vecElt = true) (hi : idx.hasTy (.int w) = true) :
    ST P (Val.insertElement vt w v e idx : M Val) (fun r s => r.hasTy vt = true ∧ P s) := by
  cases vt with
  | vec n t =>
    obtain ⟨vs, rfl, hl, hvs⟩ := Typing.vec_iff.mp hv
    obtain ⟨x, rfl⟩ := Typing.int_iff.mp hi
    unfold Val.insertElement
    simp only [Val.asVec, Val.asInt_int, pure_bind]
    refine ST.pure _ fun _ h => ⟨?_, h⟩
    unfold Val.insertLane
    split
    · split
      · refine Typing.vec_iff.mpr ⟨_, rfl, by simp [hl], fun y hy => ?_⟩
        rcases List.mem_or_eq_of_mem_set hy with h | h
        · exact hvs y h
        · subst h; exact he
      · exact Val.poisonOf_hasTy _
    · exact Val.poisonOf_hasTy _
  | _ => simp [Ty.isVec] at hvec

theorem ST.shuffle {t : Ty} {a b : Val} {mask : List (Option Nat)}
    (hshape : (match t with
      | .vec n e => (0 < n && e.isScalar && !mask.isEmpty && mask.all (·.all (· < 2 * n)))
      | _ => Bool.false) = true)
    (ha : a.hasTy t = true) (hb : b.hasTy t = true) :
    ST P (Val.shuffle t.vecElt a b mask : M Val)
      (fun r s => r.hasTy (.vec mask.length t.vecElt) = true ∧ P s) := by
  cases t with
  | vec n e =>
    simp only [Bool.and_eq_true, List.all_eq_true] at hshape
    obtain ⟨-, hmask⟩ := hshape
    obtain ⟨as, rfl, hla, has⟩ := Typing.vec_iff.mp ha
    obtain ⟨bs, rfl, hlb, hbs⟩ := Typing.vec_iff.mp hb
    unfold Val.shuffle
    simp only [Val.asVec, pure_bind]
    refine (ST.mapM_list P (fun _ v => v.hasTy e = true) fun x hx => ?_).bind fun lanes => ?_
    · cases x with
      | none => exact ST.pure _ fun _ h => ⟨Val.poisonOf_hasTy _, h⟩
      | some i =>
        have hi : i < (as ++ bs).length := by
          have := hmask _ hx; simp at this; simp; omega
        simp only [List.getElem?_eq_getElem hi]
        refine ST.pure _ fun _ h => ⟨?_, h⟩
        rcases List.mem_append.mp (List.getElem_mem hi) with h' | h'
        · exact has _ h'
        · exact hbs _ h'
    · refine ST.pure _ fun _ ⟨hrel, h⟩ => ⟨?_, h⟩
      simp only [Ty.vecElt]
      refine Typing.vec_iff.mpr ⟨lanes, rfl, hrel.length_eq.symm, fun v hv => ?_⟩
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hv
      obtain ⟨_, -, h⟩ := hrel.getElem?_rev hi
      exact h
  | _ => simp at hshape

/-! ## Memory accesses -/

theorem Mem.load_hasTy {mm : Mem} {t : Ty} {p : PPtr} {a : Nat} {v : Val}
    (h : mm.load t p a = .ok v) : v.hasTy t = true := by
  unfold Mem.load at h
  cases hd : Mem.deref p t.storeSize a <;> simp [hd, bind, Except.bind] at h
  rename_i q
  by_cases hs : t.storable = true <;> simp [hs, pure, Except.pure, throw, throwThe,
    MonadExceptOf.throw] at h
  cases hk : mm.check q t.storeSize a .read <;> simp [hk] at h
  subst h; exact decode_hasTy _ _

theorem ST.load {mod : Module} {n : Nat} (t : Ty) (p : PPtr) (a : Nat) :
    ST (Inv mod n) (IR.memRead (·.load t p a)) (fun v s => v.hasTy t = true ∧ Inv mod n s) :=
  ST.memRead_inv (fun _ _ => Mem.load_noIll _ _ _) fun _ _ _ h => Mem.load_hasTy h

/-- The load the semantics runs (`Mem.loadU`: `load` with its refusal). -/
theorem ST.loadU {mod : Module} {n : Nat} (t : Ty) (p : PPtr) (a : Nat) :
    ST (Inv mod n) (IR.memRead (·.loadU t p a)) (fun v s => v.hasTy t = true ∧ Inv mod n s) :=
  ST.memRead_inv (fun _ _ => Mem.loadU_noIll _ _ _) fun _ _ _ h =>
    Mem.load_hasTy (Mem.load_of_loadU h)

/-- A `load` under its effect check's mask (`Mem.maskUnread`), as `Inst.exec` runs it. -/
theorem ST.loadMasked {mod : Module} {n : Nat} (t : Ty) (p : PPtr) (a : Nat) (ur : List Nat) :
    ST (Inv mod n) (IR.memRead fun mm => (mm.maskUnread p ur).load t p a)
      (fun v s => v.hasTy t = true ∧ Inv mod n s) :=
  ST.memRead_inv (fun _ _ => Mem.load_noIll _ _ _) fun _ _ _ h => Mem.load_hasTy h

theorem ST.store {mod : Module} {n : Nat} {t : Ty} {v : Val} (hv : v.hasTy t = true) (p : PPtr)
    (a : Nat) : ST (Inv mod n) (IR.memWrite (·.store t p v a)) (fun _ s => Inv mod n s) :=
  ST.memWrite_inv (fun _ _ => Mem.store_noIll (admits_of_hasTy t v hv) _ _)
    fun s mm hs h => by rw [Mem.store_frames h, hs.frames]

/-- A `load` through a space (`Mem.loadVia`) under its mask, as `Inst.exec` runs it. -/
theorem ST.loadViaMasked {mod : Module} {n : Nat} (sp : AccSpace) (t : Ty) (p : PPtr) (a : Nat)
    (ur : List Nat) :
    ST (Inv mod n) (IR.memRead fun mm => (mm.maskUnread p ur).loadViaU sp t p a)
      (fun v s => v.hasTy t = true ∧ Inv mod n s) :=
  ST.memRead_inv (fun _ _ => Mem.loadViaU_noIll _ _ _ _) fun _ _ _ h =>
    Mem.load_hasTy (Mem.load_of_loadU (Mem.loadViaU_ok h))

/-- **`Mem.loadUB` is `Mem.loadU`, or refuses (`Mem.addrBarredRead`) a load `Mem.loadU` runs**: the
address-capture check comes after every check of `loadU`. -/
theorem _root_.LLVM2Lean.IR.Mem.loadUB_cases (m : Mem) (bar : List (Nat × Nat)) (t : Ty) (p : PPtr)
    (a : Nat) : m.loadUB bar t p a = m.loadU t p a ∨
      (m.loadUB bar t p a = .error Mem.addrBarredRead ∧ ∃ v, m.loadU t p a = .ok v) := by
  by_cases hb : ∀ q k, Mem.deref p t.storeSize a = .ok q → m.check q t.storeSize a .read = .ok k →
      Fixed.loadAddrBarred bar t (m.bytesOf k q t.storeSize) = false
  · exact .inl (Mem.loadUB_of_unbarred hb)
  · simp only [Classical.not_forall, Bool.not_eq_false] at hb
    obtain ⟨q, k, hd, hc, hbar⟩ := hb
    cases hs : t.storable with
    | false =>
      left
      simp [Mem.loadU, Mem.loadUB, hd, hs, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
    | true =>
      cases hr : Fixed.loadRefusal m.fixedOf t (m.bytesOf k q t.storeSize) with
      | some e' =>
        left
        simp [Mem.loadU, Mem.loadUB, hd, hs, hc, hr, bind, Except.bind, throw, throwThe,
          MonadExceptOf.throw]
      | none =>
        right
        constructor
        · simp [Mem.loadUB, hd, hs, hc, hr, hbar, bind, Except.bind, throw, throwThe,
            MonadExceptOf.throw]
        · simp [Mem.loadU, hd, hs, hc, hr, bind, Except.bind, pure, Except.pure]

/-- A successful `Mem.loadViaUB` is a successful `Mem.loadU`. -/
theorem _root_.LLVM2Lean.IR.Mem.loadViaUB_ok {m : Mem} {bar : List (Nat × Nat)} {sp : AccSpace}
    {t : Ty} {p : PPtr} {a : Nat} {v : Val} (h : m.loadViaUB bar sp t p a = .ok v) :
    m.loadU t p a = .ok v := by
  have hU : ∀ {v}, m.loadUB bar t p a = .ok v → m.loadU t p a = .ok v := fun {v} h' => by
    rcases Mem.loadUB_cases m bar t p a with e | ⟨e, -⟩
    · rw [← e]; exact h'
    · rw [e] at h'; cases h'
  have e1 : m.loadViaUB bar sp t p a = (do m.spaceCheck sp p; m.loadUB bar t p a) := by
    unfold Mem.loadViaUB; split
    · rw [Mem.spaceCheck_generic]; rfl
    · rfl
  rw [e1] at h
  cases hc : m.spaceCheck sp p with
  | error e => simp [hc, bind, Except.bind] at h
  | ok u => exact hU (by simpa [hc, bind, Except.bind] using h)

/-- `Mem.loadViaUB` meets no `illFormed` (`Mem.loadUB_cases`; its refusal is `unsupported`). -/
theorem Mem.loadViaUB_noIll {m : Mem} (bar : List (Nat × Nat)) (sp : AccSpace) (t : Ty) (p : PPtr)
    (a : Nat) : NoIll (m.loadViaUB bar sp t p a) := by
  have hU : NoIll (m.loadUB bar t p a) := by
    rcases Mem.loadUB_cases m bar t p a with h | ⟨h, -⟩ <;> rw [h]
    · exact Mem.loadU_noIll t p a
    · exact NoIll.error (by unfold Mem.addrBarredRead; trivial)
  have e1 : m.loadViaUB bar sp t p a = (do m.spaceCheck sp p; m.loadUB bar t p a) := by
    unfold LLVM2Lean.IR.Mem.loadViaUB; split
    · rw [LLVM2Lean.IR.Mem.spaceCheck_generic]; rfl
    · rfl
  rw [e1]; exact NoIll.bind (Mem.spaceCheck_noIll sp p) fun _ _ => hU

/-- A `load` through a space with the pairs `bar` a live `captures` keeps private
(`Mem.loadViaUB`) under its mask, as `Inst.exec` runs it. -/
theorem ST.loadViaMaskedB {mod : Module} {n : Nat} (bar : List (Nat × Nat)) (sp : AccSpace) (t : Ty)
    (p : PPtr) (a : Nat) (ur : List Nat) :
    ST (Inv mod n) (IR.memRead fun mm => (mm.maskUnread p ur).loadViaUB bar sp t p a)
      (fun v s => v.hasTy t = true ∧ Inv mod n s) :=
  ST.memRead_inv (fun _ _ => Mem.loadViaUB_noIll _ _ _ _ _) fun _ _ _ h =>
    Mem.load_hasTy (Mem.load_of_loadU (LLVM2Lean.IR.Mem.loadViaUB_ok h))

/-- A `store` through a space (`Mem.storeVia`), as `Inst.exec` runs it. -/
theorem ST.storeVia {mod : Module} {n : Nat} {t : Ty} {v : Val} (hv : v.hasTy t = true)
    (sp : AccSpace) (p : PPtr) (a : Nat) :
    ST (Inv mod n) (IR.memWrite (·.storeVia sp t p v a)) (fun _ s => Inv mod n s) :=
  ST.memWrite_inv (fun _ _ => Mem.storeVia_noIll (admits_of_hasTy t v hv) _ _ _)
    fun s mm hs h => by rw [Mem.store_frames (Mem.storeVia_ok h), hs.frames]

/-! ## `getelementptr` -/

theorem fieldOffsetsFrom_length (p : Bool) : ∀ (fs : List Ty) (off : Nat),
    (Ty.fieldOffsetsFrom p fs off).length = fs.length
  | [], _ => rfl
  | _ :: fs, _ => by simp [Ty.fieldOffsetsFrom, fieldOffsetsFrom_length p fs]

/-- The index walk of a `getelementptr` meets no `illFormed`: every structure step has a
non-negative index naming a field. -/
def _root_.LLVM2Lean.IR.Ty.WalkOk : Ty → List Int → Prop
  | _, [] => True
  | .arr _ e, _ :: is => e.WalkOk is
  | .vec _ e, _ :: is => e.WalkOk is
  | .struct _ fs, i :: is => 0 ≤ i ∧ ∃ e, fs[i.toNat]? = some e ∧ e.WalkOk is
  | _, _ :: _ => False

theorem ST.gepWalk : ∀ (t : Ty) (is : List Int), t.WalkOk is →
    ST P (IR.gepWalk t is) (fun _ s => P s)
  | _, [], _ => by unfold IR.gepWalk; exact ST.pure _ fun _ h => h
  | .arr _ e, _ :: is, h => by
    unfold IR.gepWalk
    exact (ST.gepWalk e is h).bind fun _ => ST.pure _ fun _ h => h
  | .vec _ e, _ :: is, h => by
    unfold IR.gepWalk
    exact (ST.gepWalk e is h).bind fun _ => ST.pure _ fun _ h => h
  | .struct p fs, i :: is, ⟨h0, e, he, h⟩ => by
    unfold IR.gepWalk
    have ho : ∃ o, (Ty.fieldOffsets p fs)[i.toNat]? = some o := by
      have := (List.getElem?_eq_some_iff.mp he).1
      exact ⟨_, List.getElem?_eq_getElem (by
        rw [Ty.fieldOffsets, fieldOffsetsFrom_length]; exact this)⟩
    obtain ⟨o, ho⟩ := ho
    simp only [he, ho, h0, ↓reduceIte]
    exact (ST.gepWalk e is h).bind fun _ => ST.pure _ fun _ h => h
  | .void, _ :: _, h | .int _, _ :: _, h | .fp _, _ :: _, h | .ptr _, _ :: _, h => h.elim

theorem _root_.LLVM2Lean.IR.Ty.WalkOk.map {f : Int → Int} (hf : ∀ i, 0 ≤ i → i < 2 ^ 63 → f i = i) :
    ∀ (t : Ty) (is : List Int), (∀ i ∈ is, i < 2 ^ 63) → t.WalkOk is → t.WalkOk (is.map f)
  | _, [], _, _ => trivial
  | .arr _ e, _ :: is, hb, h => Ty.WalkOk.map hf e is (fun i hi => hb i (List.mem_cons_of_mem _ hi)) h
  | .vec _ e, _ :: is, hb, h => Ty.WalkOk.map hf e is (fun i hi => hb i (List.mem_cons_of_mem _ hi)) h
  | .struct _ fs, i :: is, hb, ⟨h0, e, he, h⟩ => by
    have hi := hf i h0 (hb i (List.mem_cons_self ..))
    show 0 ≤ f i ∧ ∃ e, fs[(f i).toNat]? = some e ∧ e.WalkOk (is.map f)
    rw [hi]
    exact ⟨h0, e, he, Ty.WalkOk.map hf e is (fun i hi => hb i (List.mem_cons_of_mem _ hi)) h⟩
  | .void, _ :: _, _, h | .int _, _ :: _, _, h | .fp _, _ :: _, _, h | .ptr _, _ :: _, _, h => h.elim

theorem idx64_lt {w : Nat} (x : BitVec w) : (idx64 x).1 < 2 ^ 63 := by
  simp only [idx64]
  have := (x.signExtend 64).toInt_lt
  simpa using this

/-- The 64-bit index values of `gep`'s operands, if none is poison. -/
def gepBits (idxs : List ((w : Nat) × PVal w)) : Option (List (Int × Bool × Bool)) :=
  idxs.mapM (fun ⟨_, x⟩ => match x with | .val b => some (idx64 b) | .poison => none)

theorem gepBits_lt : ∀ {idxs : List ((w : Nat) × PVal w)} {bits : List (Int × Bool × Bool)},
    gepBits idxs = some bits → ∀ i ∈ bits.map (·.1), i < 2 ^ 63
  | [], bits, h => by simp [gepBits] at h; subst h; simp
  | ⟨w, x⟩ :: idxs, bits, h => by
    simp only [gepBits, List.mapM_cons, Option.bind_eq_bind] at h
    cases x with
    | poison => simp at h
    | val b =>
      simp only [Option.bind_some] at h
      cases hr : idxs.mapM (fun ⟨_, x⟩ => match x with | .val b => some (idx64 b) | .poison => none) with
      | none => rw [hr] at h; simp at h
      | some rest =>
        rw [hr] at h; simp at h; subst h
        intro i hi
        simp only [List.map_cons, List.mem_cons] at hi
        rcases hi with rfl | hi
        · exact idx64_lt b
        · exact gepBits_lt (idxs := idxs) hr i hi

theorem ST.gepTerms (t : Ty) : ∀ (is : List Int), t.WalkOk is.tail →
    ST P (IR.gepTerms t is) (fun _ s => P s)
  | [], _ => by unfold IR.gepTerms; exact ST.pure _ fun _ h => h
  | _ :: is, h => by
    unfold IR.gepTerms
    exact (ST.gepWalk t is h).bind fun _ => ST.pure _ fun _ h => h

theorem ST.blockSize? (b : BlockId) : ST P (IR.blockSize? b) (fun _ s => P s) := by
  unfold IR.blockSize?
  exact (ST.fixedOf _).bind fun _ => ST.pure _ fun _ h => h

theorem ST.blockAddr? (b : BlockId) : ST P (IR.blockAddr? b) (fun _ s => P s) := by
  unfold IR.blockAddr?
  exact (ST.fixedOf _).bind fun _ => ST.pure _ fun _ h => h

/-- **A conditional**: each branch under its case (a `refine` that, unlike `split`, does not
search the whole program for the condition). -/
theorem ST.ite_split {α : Type} {c : Prop} [Decidable c] {x y : M α} {Q : α → St → Prop}
    (hx : c → ST P x Q) (hy : ¬c → ST P y Q) : ST P (if c then x else y) Q := by
  split
  · exact hx ‹c›
  · exact hy ‹¬c›

theorem ST.gep (fl : GepFlags) (srcTy : Ty) (base : PPtr)
    (idxs : List ((w : Nat) × PVal w)) {as : AddrSpace}
    (hok : ∀ bits, gepBits idxs = some bits → srcTy.WalkOk ((bits.map (·.1)).drop 1)) :
    ST P (IR.gep fl srcTy base idxs as) (fun _ s => P s) := by
  unfold IR.gep
  split
  · rename_i bits hbits
    have hw := hok bits hbits
    have hb := gepBits_lt hbits
    dsimp only
    refine ST.ite_split (fun _ => ST.pure _ fun _ h => h) fun _ => ?_
    refine ST.ite_split (fun _ => ST.pure _ fun _ h => h) fun _ => ?_
    refine (ST.gepTerms _ _ ?_).bind fun ts => ?_
    · rw [← List.drop_one]; exact hw
    refine (ST.gepTerms _ _ ?_).bind fun us => ?_
    · rw [← List.map_tail, ← List.drop_one]
      refine Ty.WalkOk.map (fun i h0 h1 => Int.emod_eq_of_lt h0 (by omega)) _ _ (fun i hi => ?_) hw
      exact hb i (List.mem_of_mem_drop hi)
    repeat' (first
      | exact ST.pure _ fun _ h => h
      | exact ST.unsupported_bind _
      | exact ST.unsupported _
      | refine ST.ite_split (fun _ => ?_) (fun _ => ?_)
      | refine (ST.blockSize? _).bind fun _ => ?_
      | refine (ST.blockAddr? _).bind fun _ => ?_
      | refine (ST.fixedOf _).bind fun _ => ?_
      | split)
  · exact ST.pure _ fun _ h => h

end LLVM2Lean.IR.Sound
