import Equiv.Whole.StartLinkRel

/-!
# The start link: the value operations under the block renaming

The non-memory instructions of F4 (`Inst.exec`, Sem/Inst.lean in LLVM2Lean) commute with
`StartLinkRen.renVal`: integer operations (`Val.binOp`/`Val.icmp`/`Val.cast`, Value/Dyn.lean)
read no pointer, and `select`, the vector element operations and the aggregate operations
(Value/Dyn.lean:213-232, Value/Aggregate.lean:53-90) only move values. A poison constant
(`Val.poisonOf`, Value/Dyn.lean:94) has no pointer to rename; `freeze` (Value/Dyn.lean:457-470)
replaces only poison leaves, and reads one choice per leaf either way. Used by the `.ctl` arm of
`StartLinkRel.stepSim_stmt` (StartLinkRelCtl.lean).
-/

open LLVM2Lean LLVM2Lean.IR FVM Equiv.Whole.StartLinkRen

namespace Equiv.Whole.StartLinkRelVal

variable {ren : BlockId → BlockId}

theorem asInt_ren (w : Nat) (v : Val) :
    (Val.asInt w (renVal ren v) : Except Outcome (PVal w)) = Val.asInt w v := by
  cases v <;> simp [Val.asInt]

theorem asIntLanes_ren (w : Nat) (v : Val) :
    (Val.asIntLanes w (renVal ren v) : Except Outcome (List (PVal w))) = Val.asIntLanes w v := by
  cases v with
  | vec vs =>
    simp only [renVal_vec, Val.asIntLanes]
    induction vs with
    | nil => rfl
    | cons a as ih => simp [List.mapM_cons, asInt_ren, ih]
  | _ => simp [Val.asIntLanes]

theorem renVal_ofLanes (w : Nat) (xs : List (PVal w)) : renVal ren (Val.ofLanes w xs) = Val.ofLanes w xs := by
  simp [Val.ofLanes, Function.comp_def]

theorem asIntLanes_vec_ren (w : Nat) (vs : List Val) :
    (Val.asIntLanes w (Val.vec (vs.map (renVal ren))) : Except Outcome (List (PVal w))) =
      Val.asIntLanes w (Val.vec vs) := by
  simpa using asIntLanes_ren (ren := ren) w (Val.vec vs)

theorem binOp_ren (op : IBinOp) (fl : IFlags) (w : Nat) (a b : Val) :
    (Val.binOp op fl w (renVal ren a) (renVal ren b) : Except Outcome Val) = Val.binOp op fl w a b := by
  cases a <;> cases b <;> simp only [Val.binOp, renVal_int, renVal_ptr, renVal_byte, renVal_vec, renVal_agg, renVal_unit] <;>
    simp [Val.asInt, asIntLanes_vec_ren]

theorem icmp_ren (p : ICmpPred) (s : Bool) (w : Nat) (a b : Val) :
    (Val.icmp p s w (renVal ren a) (renVal ren b) : Except Outcome Val) = Val.icmp p s w a b := by
  cases a <;> cases b <;> simp only [Val.icmp, renVal_int, renVal_ptr, renVal_byte, renVal_vec, renVal_agg, renVal_unit] <;>
    simp [Val.asInt, asIntLanes_vec_ren]

theorem cast_ren (op : CastOp) (fl : CastFlags) (w v : Nat) (a : Val) :
    (Val.cast op fl w v (renVal ren a) : Except Outcome Val) = Val.cast op fl w v a := by
  cases a <;> simp only [Val.cast, renVal_int, renVal_ptr, renVal_byte, renVal_vec, renVal_agg, renVal_unit] <;>
    simp [Val.asInt, asIntLanes_vec_ren]


theorem renByte_ofRaw_map (n x k : Nat) :
    (Bytes.ofRaw n x k).map (renByte ren) = Bytes.ofRaw n x k := by
  induction n generalizing x k with
  | zero => rfl
  | succ n ih => simp [Bytes.ofRaw, renByte, ih]

mutual
theorem renVal_fill (l : Leaves) (hl : renPPtr ren l.ptr = l.ptr) :
    ∀ t : Ty, renVal ren (Val.fill l t) = Val.fill l t
  | .void => by simp [Val.fill]
  | .int w => by simp [Val.fill]
  | .byte w => by
    simp only [Val.fill, renVal_byte]
    split
    · rw [renByte_ofRaw_map]
    · simp [Byte.poisons, renByte, Byte.poison]
  | .fp f => by simp [Val.fill]
  | .ptr _ => by simp [Val.fill, hl]
  | .vec n t => by simp [Val.fill, renVal_fill l hl t]
  | .arr n t => by simp [Val.fill, renVal_fill l hl t]
  | .struct _ ts => by simp only [Val.fill, renVal_agg, renVal_fillList l hl ts]
theorem renVal_fillList (l : Leaves) (hl : renPPtr ren l.ptr = l.ptr) :
    ∀ ts : List Ty, (Val.fillList l ts).map (renVal ren) = Val.fillList l ts
  | [] => rfl
  | t :: ts => by simp [Val.fillList, renVal_fill l hl t, renVal_fillList l hl ts]
end


theorem renVal_poisonOf (t : Ty) : renVal ren (Val.poisonOf t) = Val.poisonOf t :=
  renVal_fill _ (by simp [renPPtr]) t

theorem asVec_ren (v : Val) :
    (Val.asVec (renVal ren v) : Except Outcome (List Val)) = (List.map (renVal ren)) <$> Val.asVec v := by
  cases v <;> simp [Val.asVec] <;> rfl

theorem asAgg_ren (v : Val) :
    (Val.asAgg (renVal ren v) : Except Outcome (List Val)) = (List.map (renVal ren)) <$> Val.asAgg v := by
  cases v <;> simp [Val.asAgg] <;> rfl

theorem select1_ren (t : Ty) (c a b : Val) :
    (Val.select1 t (renVal ren c) (renVal ren a) (renVal ren b) : Except Outcome Val) =
      renVal ren <$> Val.select1 t c a b := by
  simp only [Val.select1]
  cases c with
  | int w v =>
    rw [renVal_int]
    by_cases h : w = 1
    · subst h
      cases v with
      | poison => simp [PVal.selectWith, renVal_poisonOf]
      | val c => simp only [Val.asInt_int, PVal.selectWith, pure_bind]; split <;> rfl
    · simp [Val.asInt, h]; rfl
  | _ => simp [Val.asInt]; rfl

theorem select_lanes_ren (t : Ty) : ∀ (cs as bs : List Val),
    ((cs.map (renVal ren)).zip ((as.map (renVal ren)).zip (bs.map (renVal ren)))).mapM
        (fun (c, a, b) => (Val.select1 t c a b : Except Outcome Val)) =
      List.map (renVal ren) <$> (cs.zip (as.zip bs)).mapM (fun (c, a, b) => Val.select1 t c a b)
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: _, _ :: _, [] => rfl
  | c :: cs, a :: as, b :: bs => by
    simp only [List.map_cons, List.zip_cons_cons, List.mapM_cons, select1_ren,
      select_lanes_ren t cs as bs]
    cases (Val.select1 t c a b : Except Outcome Val) <;>
      cases ((cs.zip (as.zip bs)).mapM _ : Except Outcome (List Val)) <;> rfl

theorem select_ren (t : Ty) (c a b : Val) :
    (Val.select t (renVal ren c) (renVal ren a) (renVal ren b) : Except Outcome Val) =
      renVal ren <$> Val.select t c a b := by
  cases c with
  | vec cs =>
    simp only [renVal_vec, Val.select, asVec_ren, List.length_map]
    cases (Val.asVec a : Except Outcome (List Val)) with
    | error e => rfl
    | ok as =>
      cases (Val.asVec b : Except Outcome (List Val)) with
      | error e => rfl
      | ok bs =>
        show (if _ then _ else _) = renVal ren <$> (if _ then _ else _)
        simp only [List.length_map]
        split
        · erw [select_lanes_ren]
          cases ((cs.zip (as.zip bs)).mapM _ : Except Outcome (List Val)) <;>
            simp [Functor.map, Except.map]
        · rfl
  | int w v => simpa only [Val.select, renVal_int] using select1_ren (ren := ren) t (.int w v) a b
  | ptr q => simpa only [Val.select, renVal_ptr] using select1_ren (ren := ren) t (.ptr q) a b
  | byte bs => simpa only [Val.select, renVal_byte] using select1_ren (ren := ren) t (.byte bs) a b
  | agg vs => simpa only [Val.select, renVal_agg] using select1_ren (ren := ren) t (.agg vs) a b
  | unit => simpa only [Val.select, renVal_unit] using select1_ren (ren := ren) t .unit a b

theorem extractElement_ren (vt : Ty) (w : Nat) (v i : Val) :
    (Val.extractElement vt w (renVal ren v) (renVal ren i) : Except Outcome Val) =
      renVal ren <$> Val.extractElement vt w v i := by
  simp only [Val.extractElement, asVec_ren, asInt_ren]
  cases (Val.asVec v : Except Outcome (List Val)) with
  | error e => rfl
  | ok vs =>
    cases (Val.asInt w i : Except Outcome (PVal w)) with
    | error e => rfl
    | ok x =>
      show (pure _ : Except Outcome Val) = pure _
      congr 1
      cases x with
      | poison => simp [Val.extractLane, renVal_poisonOf]
      | val i =>
        simp only [Val.extractLane, List.getElem?_map]
        cases vs[i.toNat]? <;> simp [renVal_poisonOf]


theorem insertElement_ren (vt : Ty) (w : Nat) (v e i : Val) :
    (Val.insertElement vt w (renVal ren v) (renVal ren e) (renVal ren i) : Except Outcome Val) =
      renVal ren <$> Val.insertElement vt w v e i := by
  simp only [Val.insertElement, asVec_ren, asInt_ren]
  cases (Val.asVec v : Except Outcome (List Val)) with
  | error e => rfl
  | ok vs =>
    cases (Val.asInt w i : Except Outcome (PVal w)) with
    | error e => rfl
    | ok x =>
      show (pure _ : Except Outcome Val) = pure _
      congr 1
      cases x with
      | poison => simp [Val.insertLane, renVal_poisonOf]
      | val i =>
        simp only [Val.insertLane, List.length_map]
        split <;> simp [renVal_poisonOf, List.map_set]

theorem shuffle_lanes_ren (t : Ty) (cs : List Val) : ∀ mask : List (Option Nat),
    (mask.mapM (fun
      | none => pure (Val.poisonOf t)
      | some i => match (cs.map (renVal ren))[i]? with
        | some l => pure l
        | none => throwIllFormed "shufflevector: mask index out of range") : Except Outcome (List Val)) =
    List.map (renVal ren) <$> (mask.mapM (fun
      | none => pure (Val.poisonOf t)
      | some i => match cs[i]? with
        | some l => pure l
        | none => throwIllFormed "shufflevector: mask index out of range") : Except Outcome (List Val))
  | [] => rfl
  | x :: xs => by
    rw [List.mapM_cons, List.mapM_cons, shuffle_lanes_ren t cs xs]
    cases x with
    | none =>
      cases (xs.mapM _ : Except Outcome (List Val)) <;> simp [renVal_poisonOf] <;> rfl
    | some i =>
      simp only [List.getElem?_map]
      cases cs[i]? with
      | none => rfl
      | some l => cases (xs.mapM _ : Except Outcome (List Val)) <;> rfl

theorem shuffle_ren (t : Ty) (a b : Val) (mask : List (Option Nat)) :
    (Val.shuffle t (renVal ren a) (renVal ren b) mask : Except Outcome Val) =
      renVal ren <$> Val.shuffle t a b mask := by
  simp only [Val.shuffle, asVec_ren]
  cases (Val.asVec a : Except Outcome (List Val)) with
  | error e => rfl
  | ok as =>
    cases (Val.asVec b : Except Outcome (List Val)) with
    | error e => rfl
    | ok bs =>
      simp only [Functor.map, Except.map, bind, Except.bind, ← List.map_append]
      generalize as ++ bs = cs
      have h := shuffle_lanes_ren (ren := ren) t cs mask
      erw [h]
      cases (mask.mapM _ : Except Outcome (List Val)) <;> simp [Functor.map, Except.map, pure, Except.pure]

theorem extractValue_ren : ∀ (v : Val) (is : List Nat),
    (Val.extractValue (renVal ren v) is : Except Outcome Val) = renVal ren <$> Val.extractValue v is
  | v, [] => rfl
  | v, i :: is => by
    simp only [Val.extractValue, asAgg_ren]
    cases (Val.asAgg v : Except Outcome (List Val)) with
    | error e => rfl
    | ok vs =>
      simp only [Functor.map, Except.map, bind, Except.bind, List.getElem?_map]
      cases h : vs[i]? with
      | none => rfl
      | some e => have := extractValue_ren e is; simp only [Functor.map] at this; exact this

theorem insertValue_ren : ∀ (v e : Val) (is : List Nat),
    (Val.insertValue (renVal ren v) (renVal ren e) is : Except Outcome Val) =
      renVal ren <$> Val.insertValue v e is
  | v, e, [] => rfl
  | v, e, i :: is => by
    simp only [Val.insertValue, asAgg_ren]
    cases (Val.asAgg v : Except Outcome (List Val)) with
    | error e => rfl
    | ok vs =>
      simp only [Functor.map, Except.map, bind, Except.bind, List.getElem?_map]
      cases h : vs[i]? with
      | none => rfl
      | some c =>
        have := insertValue_ren c e is
        simp only [Functor.map] at this
        simp only [Option.map_some, this]
        cases (Val.insertValue c e is : Except Outcome Val) with
        | error _ => rfl
        | ok r => simp [pure, Except.pure, List.map_set, Except.map]


theorem renPPtr_freezeWith (c : BitVec 64) (p : PPtr) :
    renPPtr ren (p.freezeWith c) = (renPPtr ren p).freezeWith c := by
  cases p <;> rfl

theorem renByte_freezeWith (c : BitVec 8) (b : Byte) :
    renByte ren (b.freezeWith c) = (renByte ren b).freezeWith c := by
  cases b <;> rfl

theorem renBytes_freezeWith (o : FreezeChoice) : ∀ (k : Nat) (bs : List Byte),
    (Bytes.freezeWith o k bs).map (renByte ren) = Bytes.freezeWith o k (bs.map (renByte ren))
  | _, [] => rfl
  | k, b :: bs => by
    simp [Bytes.freezeWith, renByte_freezeWith, renBytes_freezeWith o (k + 1) bs]

mutual
theorem renVal_freezeWith (o : FreezeChoice) : ∀ (k : Nat) (v : Val),
    ((renVal ren v).freezeWith o k) = (renVal ren (v.freezeWith o k).1, (v.freezeWith o k).2)
  | k, .int w a => by simp [Val.freezeWith]
  | k, .ptr p => by simp [Val.freezeWith, renPPtr_freezeWith]
  | k, .byte bs => by simp [Val.freezeWith, renBytes_freezeWith]
  | k, .vec vs => by
    simp only [renVal_vec, Val.freezeWith, renVal_freezeList o k vs]
  | k, .agg vs => by
    simp only [renVal_agg, Val.freezeWith, renVal_freezeList o k vs]
  | k, .unit => by simp [Val.freezeWith]
theorem renVal_freezeList (o : FreezeChoice) : ∀ (k : Nat) (vs : List Val),
    Val.freezeList o k (vs.map (renVal ren)) =
      ((Val.freezeList o k vs).1.map (renVal ren), (Val.freezeList o k vs).2)
  | k, [] => rfl
  | k, v :: vs => by
    simp only [List.map_cons, Val.freezeList, renVal_freezeWith o k v,
      renVal_freezeList o _ vs]
end

theorem leaves_renVal : ∀ v : Val, (renVal ren v).leaves = v.leaves := by
  intro v
  have := renVal_freezeWith (ren := ren) (fun _ _ => 0) 0 v
  have h1 := congrArg Prod.snd this
  simp only [Val.freezeWith_next] at h1
  omega

end Equiv.Whole.StartLinkRelVal
