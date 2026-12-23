import LLVM2Lean.IR.Memory.Encode
import LLVM2Lean.IR.Value.Dyn

/-!
# What a load decodes has the loaded type

(docs: types and values, "Values and their types")

`decode t bs` has type `t` whatever the bytes `bs` (`decode_hasTy`), with its helpers on the
chunks and lanes it reads. Stated beside the memory's encoding rather than with the checker's
soundness (`IR/Sound/Ops.lean`), so that a proof over the threads' semantics, which does not reach
the soundness proofs, reads it too.
-/

namespace LLVM2Lean.IR

open LLVM2Lean FVM

/-- `Val.allHaveTy` holds of a list exactly when each value has the type. -/
theorem Val.allHaveTy_iff {vs : List Val} {t : Ty} :
    Val.allHaveTy vs t = true ↔ ∀ v ∈ vs, v.hasTy t = true := by
  induction vs with
  | nil => simp [Val.allHaveTy]
  | cons v vs ih => simp [Val.allHaveTy, ih]

theorem chunks_length (k : Nat) : ∀ (n : Nat) (bs : List Byte), (Bytes.chunks k n bs).length = n
  | 0, _ => rfl
  | n + 1, bs => by simp [Bytes.chunks, chunks_length k n]

theorem unpackLanes_length (w : Nat) : ∀ (n d mm : Nat), (unpackLanes w n d mm).length = n
  | 0, _, _ => rfl
  | n + 1, d, mm => by simp [unpackLanes, unpackLanes_length w n]

theorem unpackLanes_hasTy (w : Nat) : ∀ (n d mm : Nat), ∀ x ∈ unpackLanes w n d mm,
    x.hasTy (.int w) = true
  | 0, _, _ => by simp [unpackLanes]
  | n + 1, d, mm => by
    intro x hx
    simp only [unpackLanes, List.mem_cons] at hx
    rcases hx with rfl | hx
    · simp [Val.hasTy]
    · exact unpackLanes_hasTy w n _ _ x hx

mutual
/-- **What a load reads has the loaded type**, whatever the bytes. -/
theorem decode_hasTy : ∀ (t : Ty) (bs : List Byte), (decode t bs).hasTy t = true
  | .void, _ => rfl
  | .int w, _ => by simp [decode]
  | .fp f, _ => by simp [decode, Val.hasTy]
  | .ptr _, _ => rfl
  | .byte w, bs => by simp [decode, Val.hasTy]
  | .vec n t, bs => by
    unfold decode
    split
    · simp only [Val.hasTy, List.length_map, chunks_length, BEq.rfl, Bool.true_and]
      exact decode_all t _
    · split
      · split
        · simp only [Val.hasTy, unpackLanes_length, BEq.rfl, Bool.true_and]
          exact Val.allHaveTy_iff.mpr (unpackLanes_hasTy _ _ _ _)
        · simp only [Val.hasTy, List.length_replicate, BEq.rfl, Bool.true_and]
          exact Val.allHaveTy_iff.mpr fun x hx => by
            rw [List.eq_of_mem_replicate hx]; simp [Val.hasTy]
      · simp only [Val.hasTy, List.length_map, chunks_length, BEq.rfl, Bool.true_and]
        exact decode_all t _
  | .arr n t, bs => by
    simp only [decode, Val.hasTy, List.length_map, chunks_length, BEq.rfl, Bool.true_and]
    exact decode_allTake t _ _
  | .struct p fs, bs => by
    simp only [decode, Val.hasTy]
    exact decodeFields_hasTy p fs bs 0
theorem decode_all (t : Ty) : ∀ (cs : List (List Byte)),
    Val.allHaveTy (cs.map (decode t)) t = true
  | [] => rfl
  | c :: cs => by
    simp only [List.map_cons, Val.allHaveTy, Bool.and_eq_true]
    exact ⟨decode_hasTy t c, decode_all t cs⟩
theorem decode_allTake (t : Ty) (k : Nat) : ∀ (cs : List (List Byte)),
    Val.allHaveTy (cs.map fun c => decode t (c.take k)) t = true
  | [] => rfl
  | c :: cs => by
    simp only [List.map_cons, Val.allHaveTy, Bool.and_eq_true]
    exact ⟨decode_hasTy t _, decode_allTake t k cs⟩
theorem decodeFields_hasTy (p : Bool) : ∀ (fs : List Ty) (bs : List Byte) (off : Nat),
    Val.haveTys (decodeFields p fs bs off) fs = true
  | [], _, _ => rfl
  | t :: ts, bs, off => by
    simp only [decodeFields, Val.haveTys, Bool.and_eq_true]
    exact ⟨decode_hasTy t _, decodeFields_hasTy p ts _ _⟩
end

end LLVM2Lean.IR
