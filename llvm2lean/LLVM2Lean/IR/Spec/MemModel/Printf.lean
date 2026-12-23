import LLVM2Lean.IR.Spec.MemModel.Lens
import LLVM2Lean.IR.Sem.Libc
import LLVM2Lean.IR.Memory.Model.Laws

/-!
# `printf`'s final memory is reached by `store`s

`printf` (`Libc.exec`, `IR/Sem/Libc.lean`) reads its format string (`cStr`), judges the
conversions' accesses (`checkEffect`, whose `initializes` poison writes are access policy), then
runs `Libc.format` on the memory it reads at that point and sets the memory `format` returns
(`setMem`). **That memory is reached from the one `format` reads by successful `store`s of the
instance** (`format_stores`, `Stores`), those of the `%n` conversions (`Libc.storeCount`, a
`Mem.store` of the count). `Stores` is a relation, not a program of `memOp` steps: it gives
`Mem.Wf` and the rely `GRel` of the final memory (`Stores.wf`, `Stores.grel`), but no frame, since
it does not say which cells the `%n` stores wrote.

The `%s` reads `format` makes on the way call `Mem.readCStr` on the memory `format` holds at that
point: the function the operation `cStr` answers with (`run_cStr`, which unfolds the handler), on a
memory that `store`s reach from the one `format` reads. No lemma follows `format`'s loop read by
read to identify those reads with runs of `cStr`. `format` takes the whole memory as an argument
(`format (← getMem)`, a read outside the handler), so it is a relation and not a program of
operations: nothing here says how its reads and stores would interleave as steps of the handler
(`MemModel.Coverage`).
-/

namespace LLVM2Lean.IR.MemInst

open LLVM2Lean FVM LLVM2Lean.IR FVM.SemM FVM.Memory MemModel

/-- The read of a C string is the operation `cStr`: it answers `Mem.readCStr` and changes
nothing. -/
theorem run_cStr (p : PPtr) (max : Option Nat) (m : Mem) :
    MemModel.run (μ := Mem) (Op.cStr p max) m = withMem m (m.readCStr p max) := rfl

/-- **`m'` is reached from `m` by successful `store`s** of the instance. -/
inductive Stores : Mem → Mem → Prop
  | refl (m : Mem) : Stores m m
  | step {m m₁ m' : Mem} (t : Ty) (p : PPtr) (v : Val) (a : Nat) :
      MemInst.run (Op.store {} t p v a) m = .ok ((), m₁) → Stores m₁ m' → Stores m m'

theorem Stores.trans {m₁ m₂ m₃ : Mem} (h₁ : Stores m₁ m₂) (h₂ : Stores m₂ m₃) : Stores m₁ m₃ := by
  induction h₁ with
  | refl => exact h₂
  | step t p v a h _ ih => exact .step t p v a h (ih h₂)

/-- The stores keep `Mem.Wf` (`wf_run`). -/
theorem Stores.wf {m m' : Mem} (h : Stores m m') (hw : m.Wf) : m'.Wf := by
  induction h with
  | refl => exact hw
  | step t p v a h _ ih =>
    exact ih (LawfulMemModel.wf_run (μ := Mem) (Op.store {} t p v a) _ _ () hw h)

/-- The stores move the global part within the rely (`glob_rel`, `GRel.trans`). -/
theorem Stores.grel {m m' : Mem} (h : Stores m m') (hw : m.Wf) :
    MemInst.GRel (globOf m) (globOf m') := by
  induction h with
  | refl => exact GRel.refl _
  | step t p v a h _ ih =>
    exact GRel.trans (LawfulMemModel.glob_rel (μ := Mem) (Op.store {} t p v a) _ _ () hw h)
      (ih (LawfulMemModel.wf_run (μ := Mem) (Op.store {} t p v a) _ _ () hw h))

/-- A `%n` conversion is one `store` (`Libc.storeCount`). -/
theorem storeCount_stores {mem mem' : Mem} {s : Libc.Spec} {a : Libc.Arg} {count : Nat}
    (h : Libc.storeCount mem s a count = .ok mem') : Stores mem mem' := by
  unfold Libc.storeCount at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · rename_i p _
        have h' : MemInst.run (Op.store {} (.int s.len.convWidth) p
            (.int s.len.convWidth (.val (BitVec.ofNat s.len.convWidth count)))
            (s.len.convWidth / 8)) mem = .ok ((), mem') := by
          show unitAns (mem.store _ _ _ _) = _
          rw [h]
          rfl
        exact .step _ _ _ _ h' (.refl _)

/-- **`format` (its loop) reaches its memory by `store`s.** -/
theorem format_go_stores (bulk : Option Nat) (fuel : Nat) (cs : List Char)
    (args : List Libc.Arg) (out : Array Char) (mem : Mem) (acc : List Libc.Acc) (dfr blind : Bool) :
    ∀ r, Libc.format.go bulk fuel cs args out mem acc dfr blind = .ok r → Stores mem r.2.1 := by
  fun_induction Libc.format.go bulk fuel cs args out mem acc dfr blind with
  | case1 => intro r h; cases h
  | case2 => intro r h; cases h; exact .refl _
  | case3 _ _ _ _ _ _ _ _ ih => exact ih
  | case5 _ _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | case4 n cs args out mem acc dfr blind _ ih2 ih1 =>
    intro r h
    simp only [bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · split at h
          · cases h
          · rename_i mem' hst
            split at h
            · cases h
            · exact (storeCount_stores hst).trans (ih2 _ _ _ _ _ _ h)
        · split at h
          · cases h
          · split at h
            · split at h
              · cases h
              · split at h
                · cases h
                · exact ih1 _ _ _ _ _ _ _ h
            · exact ih1 _ _ _ _ _ _ _ h

/-- **`format`'s memory is reached by `store`s**: the memory `printf` sets is related to the one
`format` reads by the instance's successful `store`s. -/
theorem format_stores {mem mem' : Mem} {fmt : List Char} {args : List Libc.Arg}
    {bulk : Option Nat} {out : Array Char} {accs : List Libc.Acc}
    (h : Libc.format mem fmt args bulk = .ok (out, mem', accs)) : Stores mem mem' :=
  format_go_stores bulk _ _ _ _ _ _ _ _ _ h

end LLVM2Lean.IR.MemInst
