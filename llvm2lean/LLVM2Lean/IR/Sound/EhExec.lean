import LLVM2Lean.IR.Sound.EnvStep

/-!
# The C++ runtime's functions (docs: calls, "Exceptions"): `EhExecOk`

`Eh.exec` on arguments of its prototype raises no `illFormed`, keeps the invariant (a registered
exit handler is a pointer with a pointer argument), returns a value of the prototype's return
type, and unwinds with a `{ ptr, i32 }` payload.
-/

namespace LLVM2Lean.IR.Sound

open LLVM2Lean FVM LLVM2Lean.IR
variable {w : Who}

variable {m : Module} {n : Nat}

namespace Mem
variable {mm mm' : LLVM2Lean.IR.Mem}

theorem malloc_noIll (fam : Fam) (size align : Nat) (s : Bool) (c : Nat) :
    NoIll (mm.malloc fam size align s c) := by
  unfold LLVM2Lean.IR.Mem.malloc
  split
  · exact NoIll.ok _
  · exact Mem.alloc_noIll _ _ _ _ _

theorem malloc_frames {fam : Fam} {size align c : Nat} {s : Bool} {p : Ptr}
    (h : mm.malloc fam size align s c = .ok (p, mm')) : mm'.frames = mm.frames := by
  unfold LLVM2Lean.IR.Mem.malloc at h
  split at h
  · cases h; rfl
  · exact Mem.alloc_frames h

theorem free_noIll (fam : Fam) (p : PPtr) : NoIll (mm.free fam p) := by
  unfold LLVM2Lean.IR.Mem.free
  repeat' (first | exact NoIll.ok _ | exact NoIll.ub _ | exact NoIll.error trivial | split)

theorem free_frames {fam : Fam} {p : PPtr} (h : mm.free fam p = .ok mm') : mm'.frames = mm.frames := by
  unfold LLVM2Lean.IR.Mem.free at h
  repeat' (split at h)
  all_goals first | (cases h; rfl) | (cases h)

end Mem

theorem ST.discard {α : Type} {P : St → Prop} {x : M α} {Q : St → Prop}
    (h : ST P x (fun _ s => Q s)) : ST P (Functor.discard x) (fun _ s => Q s) := by
  show ST P ((fun _ => ()) <$> x) _
  exact ST.map h

theorem ST.caught {P : St → Prop} : ST P Eh.caught (fun _ s => P s) := by
  unfold Eh.caught
  exact ST.get.bind fun _ => ST.pure _ fun _ h => h.2

theorem ST.release (p : Ptr) : ST (Inv m n) (Eh.release p) (fun _ s => Inv m n s) := by
  unfold Eh.release
  refine ST.get.bind fun _ => ?_
  refine ((ST.checkFree (P := Inv m n) _ _ _).pre fun _ h => h.2).bind fun _ => ?_
  refine (ST.memWrite_inv (fun _ _ => Mem.free_noIll _ _) fun s mm hs h => by
    rw [Mem.free_frames h, hs.frames]).bind fun _ => ?_
  -- The callback cut (`StG.extFreeCut?`), then the function-`nofree` verdict (UB).
  split
  · split
    · exact ST.throw_bind (e := .cut _) trivial
    · exact ST.ub _
  · split
    · exact ST.throw_bind (e := .cut _) trivial
    · exact ST.pure _ fun _ h => h

theorem ST.allocate (k : Nat) :
    ST (Inv m n) (Eh.allocate k) (fun v s => v.hasTy .ptr = true ∧ Inv m n s) := by
  unfold Eh.allocate
  refine (ST.chooseInt.post fun _ s ⟨s₀, h, hs⟩ => hs ▸ h.bump _).bind fun c => ?_
  dsimp only
  split
  · exact (ST.emit _).bind fun _ => ST.throw_bind (e := .trap) trivial
  refine (ST.chooseInt.post fun _ s ⟨s₀, h, hs⟩ => hs ▸ h.bump _).bind fun c => ?_
  refine (ST.liftMem_inv (R := fun _ => True) (k := n) (fun _ _ => Mem.malloc_noIll _ _ _ _ _)
    fun s q mm hs h => ⟨trivial, by rw [Mem.malloc_frames h, hs.frames]⟩).bind fun p => ?_
  refine ((ST.setField p _ (t := .arr 3 .ptr) rfl).pre fun s h => h.2).bind fun _ => ?_
  exact ST.pure _ fun _ h => ⟨rfl, h⟩

theorem ST.ehFree {obj : Val} (hobj : obj.hasTy .ptr = true) :
    ST (Inv m n) (Eh.free obj) (fun _ s => Inv m n s) := by
  unfold Eh.free
  refine (ST.excBlock _ hobj).bind fun p => ?_
  refine (ST.getPtrField _ p _).bind fun q => ?_
  dsimp only
  split <;> first | exact ST.ub_bind _ | exact ST.release p

theorem ST.throw_ {obj tinfo dtor : Val} (hobj : obj.hasTy .ptr = true)
    (ht : tinfo.hasTy .ptr = true) (hd : dtor.hasTy .ptr = true) :
    ST (Inv m n) (Eh.throw_ obj tinfo dtor) (fun v s => v.hasTy Ty.lpad = true ∧ Inv m n s) := by
  obtain ⟨tq, rfl⟩ := Typing.ptr_iff.mp ht
  obtain ⟨dq, rfl⟩ := Typing.ptr_iff.mp hd
  unfold Eh.throw_
  refine (ST.excBlock _ hobj).bind fun p => ?_
  refine (ST.getPtrField _ p _).bind fun q => ?_
  have tail : ST (Inv m n) (do
      Eh.setField p Eh.tinfoOff (.arr 2 .ptr) (.agg [.ptr tq, .ptr dq])
      (Pure.pure (Eh.payload obj 0) : M Val)) (fun v s => v.hasTy Ty.lpad = true ∧ Inv m n s) :=
    (ST.setField p _ (t := .arr 2 .ptr) rfl).bind fun _ =>
      ST.pure _ fun _ h => ⟨lpad_iff.mpr ⟨obj, _, rfl, hobj, by simp [Val.hasTy]⟩, h⟩
  simp only [Val.asPtr_ptr, pure_bind]
  repeat' (first
    | exact ST.ub_bind _
    | exact tail
    | refine (ST.getAddrs.post fun _ _ h => h.2).bind fun _ => ?_
    | split)

theorem ST.beginCatch {exn : Val} (h : exn.hasTy .ptr = true) :
    ST (Inv m n) (Eh.beginCatch exn) (fun v s => v.hasTy .ptr = true ∧ Inv m n s) := by
  unfold Eh.beginCatch
  refine (ST.excBlock _ h).bind fun p => ?_
  refine (ST.discard (ST.thrownType _ p)).bind fun _ => ?_
  refine ST.caught.bind fun st => ?_
  dsimp only
  split
  · exact ST.unsupported_bind _
  · unfold Eh.setCaught
    exact (ST.modify (Q := fun _ s => Inv m n s) fun s hs => hs.setEh _).bind fun _ =>
      ST.getField p _ .ptr

theorem ST.endCatch : ST (Inv m n) Eh.endCatch (fun _ s => Inv m n s) := by
  unfold Eh.endCatch
  refine ST.caught.bind fun st => ?_
  split
  · refine (ST.getPtrField _ _ _).bind fun q => ?_
    dsimp only
    unfold Eh.setCaught
    split <;> first
      | exact ST.unsupported_bind _
      | exact (ST.modify (Q := fun _ s => Inv m n s) fun s (hs : Inv m n s) => hs.setEh _).bind
          fun _ => ST.release _
  · exact ST.ub _

theorem ST.getExceptionPtr {exn : Val} (h : exn.hasTy .ptr = true) :
    ST (Inv m n) (Eh.getExceptionPtr exn) (fun v s => v.hasTy .ptr = true ∧ Inv m n s) := by
  unfold Eh.getExceptionPtr
  refine (ST.excBlock _ h).bind fun p => ?_
  refine (ST.discard (ST.thrownType _ p)).bind fun _ => ?_
  exact ST.getField p _ .ptr

theorem ST.atexit {dtor obj : Val} (hd : dtor.hasTy .ptr = true) (ho : obj.hasTy .ptr = true) :
    ST (Inv m n) (Eh.atexit dtor obj) (fun v s => v.hasTy (.int 32) = true ∧ Inv m n s) := by
  unfold Eh.atexit
  refine (ST.modify (Q := fun _ s => Inv m n s) fun s hs => ⟨hs.ok.setAtexit fun hd' h => ?_,
    hs.frames⟩).bind fun _ => ST.pure _ fun _ h => ⟨rfl, h⟩
  simp only [List.mem_cons] at h
  rcases h with rfl | h
  · exact ⟨Typing.ptr_iff.mp hd, ho⟩
  · exact hs.ok.handlers _ h

/-- **The C++ runtime's functions** (`EhExecOk`). -/
theorem ehExecOk : EhExecOk m := by
  intro f dc args n hf hargs
  have hty : dc.ty = f.ty := by
    simp only [Eh.Fn.ofDecl?, Option.filter_eq_some_iff, beq_iff_eq] at hf; exact hf.2.symm
  rw [hty] at hargs ⊢
  unfold Eh.exec
  by_cases hp : Val.hasPoisonList args = true
  · simp only [hp, ↓reduceIte]; exact ST.ub_bind _
  simp only [hp, Bool.false_eq_true, ↓reduceIte]
  cases f with
  | allocateException =>
    obtain ⟨a, rfl, ha⟩ := args_one hargs
    obtain ⟨x, rfl⟩ := Typing.int_iff.mp ha
    simp only [Val.asInt_int, pure_bind]
    split
    · exact (ST.allocate _).bind fun v => ST.pure _ fun _ ⟨hv, h⟩ =>
        ⟨⟨fun v' he => by cases he; exact hv, fun _ he => by cases he⟩, h⟩
    · exact ST.ub _
  | freeException =>
    obtain ⟨a, rfl, ha⟩ := args_one hargs
    exact (ST.ehFree ha).bind fun _ => ST.pure _ fun _ h =>
      ⟨⟨fun v' he => by cases he; rfl, fun _ he => by cases he⟩, h⟩
  | throw_ =>
    obtain ⟨a, b, c, rfl, ha, hb, hc⟩ := args_three hargs
    exact (ST.throw_ ha hb hc).bind fun v => ST.pure _ fun _ ⟨hv, h⟩ =>
      ⟨⟨(fun _ he => by cases he), fun p he => by cases he; exact hv⟩, h⟩
  | rethrow =>
    rw [args_zero hargs]; exact ST.unsupported _
  | beginCatch =>
    obtain ⟨a, rfl, ha⟩ := args_one hargs
    exact (ST.beginCatch ha).bind fun v => ST.pure _ fun _ ⟨hv, h⟩ =>
      ⟨⟨fun v' he => by cases he; exact hv, fun _ he => by cases he⟩, h⟩
  | endCatch =>
    rw [args_zero hargs]
    exact ST.endCatch.bind fun _ => ST.pure _ fun _ h =>
      ⟨⟨fun v' he => by cases he; rfl, fun _ he => by cases he⟩, h⟩
  | getExceptionPtr =>
    obtain ⟨a, rfl, ha⟩ := args_one hargs
    exact (ST.getExceptionPtr ha).bind fun v => ST.pure _ fun _ ⟨hv, h⟩ =>
      ⟨⟨fun v' he => by cases he; exact hv, fun _ he => by cases he⟩, h⟩
  | atexit =>
    obtain ⟨a, b, c, rfl, ha, hb, -⟩ := args_three hargs
    exact (ST.atexit ha hb).bind fun v => ST.pure _ fun _ ⟨hv, h⟩ =>
      ⟨⟨fun v' he => by cases he; exact hv, fun _ he => by cases he⟩, h⟩

end LLVM2Lean.IR.Sound
