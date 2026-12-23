import LLVM2Lean.IR.CallKept.Ops

/-!
# The variadic definitions' steps keep a call's assertion (`IR/Sem/VaList.lean`)

The caller's note of a call's extra arguments (`vaNoteCall`), the callee's entry taking it
(`vaTakeCall`) and reading the `byval` copies (`vaPrep`), and the exit check (`vaExit`) read the
state, rewrite the activations' records (`St.acts`) or read memory: they keep `CallKept` (`Keeps`),
and they are leaves of `ck_keeps_leaf` for every importer. The areas (`vaBuild`, `vaAreas`), which
the first `va_start` makes, are two `alloca`s in the running frame and the activation's record (a
`modify`), which keep its assertion (`fnKept_alloca`); their images are written after the tag
(`vaFill`, `callKept_initGlobal`), and the tag's store is `va_start`'s own (`fnKept_vaStartExec`).
-/

namespace LLVM2Lean.IR.CallKept

open LLVM2Lean FVM LLVM2Lean.IR MemInst
variable {w : Who}

theorem keeps_vaNoteCall {fty : FnTy} {code : Code} {args : List Arg} :
    Keeps (vaNoteCall fty code args : M Unit) := by
  unfold vaNoteCall; ck_keeps

theorem keeps_vaTakeCall : Keeps (vaTakeCall : M (Option (List (Ty × Option (Nat × Nat))))) := by
  unfold vaTakeCall; ck_keeps

theorem keeps_vaPrep {fn : Func} {args : List Val} {ins : List (Ty × Option (Nat × Nat))} :
    Keeps (vaPrep fn args ins : M VaPrep) := by
  unfold vaPrep
  repeat' (first
    | keeps_struct
    | with_reducible exact keeps_asPtr
    | ck_keeps_leaf)

theorem keeps_vaExit {fn : Func} : Keeps (vaExit fn : M Unit) := by
  unfold vaExit; ck_keeps

macro_rules
  | `(tactic| ck_keeps_leaf) => `(tactic| first
    | with_reducible exact keeps_vaNoteCall
    | with_reducible exact keeps_vaTakeCall
    | with_reducible exact keeps_vaPrep
    | with_reducible exact keeps_vaExit)

/-- An `alloca` in the running frame keeps its assertion (`fnKept_alloca`). -/
theorem fnKept_allocaReq (g : Glob) (size align : Nat) (sd : Bool) (c : Nat) :
    KT (fun s => FnKept g (globOf s.mem)) (liftMem fun x => x.alloca size align sd c)
      (fun _ s => FnKept g (globOf s.mem)) :=
  KT.liftMem fun _ h _ _ hm => fnKept_alloca h hm

/-- A store keeps a running frame's assertion (`callKept_storeVia`). -/
theorem fnKept_storeReq (g : Glob) (sp : AccSpace) (t : Ty) (p : PPtr) (v : Val) (a : Nat) :
    KT (fun s => FnKept g (globOf s.mem)) (memWrite fun x => x.storeVia sp t p v a)
      (fun _ s => FnKept g (globOf s.mem)) :=
  KT.memWrite fun _ h _ hm => h.callKept (callKept_storeVia hm)

/-- A state update outside the memory keeps a running frame's assertion. -/
theorem fnKept_modify (g : Glob) (f : St → St) (hf : ∀ s, (f s).mem = s.mem) :
    KT (fun s => FnKept g (globOf s.mem)) (modify f : M Unit)
      (fun _ s => FnKept g (globOf s.mem)) :=
  KT.modify fun s h => by rw [hf s]; exact h

/-- **The areas** (`vaBuild`, at the first `va_start`) keep a running frame's assertion: two
`alloca`s in its frame, the activation's record. -/
theorem fnKept_vaBuild (g : Glob) (pr : VaPrep) :
    KT (fun s => FnKept g (globOf s.mem)) (vaBuild pr : M VaRec)
      (fun _ s => FnKept g (globOf s.mem)) := by
  unfold vaBuild
  simp only [access_mem, memAccess_alloca]
  repeat' (first
    | with_reducible exact KT.pure _ fun _ h => h
    | ((with_reducible refine KT.modify ?_) <;> (intro _ h; exact h))
    | ((with_reducible refine (fnKept_modify g _ ?_).bind fun _ => ?_) <;> try (intro _; rfl))
    | with_reducible refine Keeps.chooseInt.kt_bind (fnKept_ext g) fun _ => ?_
    | with_reducible refine (fnKept_allocaReq g _ _ _ _).bind fun _ => ?_
    | split
    | dsimp only)

/-- **The activation's areas** (`vaAreas`): the record it has, or the areas made. -/
theorem fnKept_vaAreas (g : Glob) :
    KT (fun s => FnKept g (globOf s.mem)) (vaAreas : M (VaRec × Option VaPrep))
      (fun _ s => FnKept g (globOf s.mem)) := by
  unfold vaAreas
  repeat' (first
    | with_reducible exact KT.pure _ fun _ h => h
    | with_reducible refine (fnKept_vaBuild g _).bind fun _ => ?_
    | with_reducible exact KT.unsupported _
    | with_reducible refine Keeps.get.kt_bind (fnKept_ext g) fun _ => ?_
    | split
    | dsimp only)

/-- **An area's image** (`vaFill`): a record read, then a write of bytes (`callKept_initGlobal`). -/
theorem keeps_vaFill {p : Ptr} {bs : List Byte} : Keeps (vaFill p bs : M Unit) := by
  unfold vaFill
  repeat' (first
    | keeps_struct
    | ((with_reducible refine Keeps.memWrite ?_) <;> (intro _ _ h; exact callKept_initGlobal h))
    | ck_keeps_leaf)

end LLVM2Lean.IR.CallKept
