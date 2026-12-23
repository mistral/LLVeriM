import LLVM2Lean.IR.Sound.Float
import LLVM2Lean.IR.Sem.Atomic

/-!
# The read-modify-writes raise no `illFormed`

(docs: reading a module, "The checker is sound"; memory access and addressing operations, "cmpxchg
and atomicrmw")

`Mem.rmw` raises no `illFormed` and keeps the frames when its update does neither on a value of
the accessed type, whatever the block records it reads (`Mem.fixedOf`), and asks to write only
values of that type (`Mem.rmw_noIll`, `Mem.rmw_frames`);
the updates of `cmpxchg` and `atomicrmw` (`IR/Sem/Atomic.lean`) do so on well-typed operands, and
give results of the instructions' result types (`cmpxchgUpd_ok`, `rmwIntUpd_ok`, `rmwFpUpd_ok`).
`instOk`'s cases for the two instructions are these facts through `ST.rmw`.
-/

namespace LLVM2Lean.IR.Sound

open LLVM2Lean FVM LLVM2Lean.IR

/-- An update well typed at `t`: on a value of type `t`, whatever the block records, it raises no
`illFormed`, writes only values of type `t`, and gives results satisfying `R`. -/
structure UpdOk (t : Ty) (R : Val → Prop) (f : Mem.RmwUpd) : Prop where
  noIll : ∀ rs v, v.hasTy t = true → NoIll (f rs v)
  wr : ∀ rs v r w, v.hasTy t = true → f rs v = .ok (r, some w) → w.hasTy t = true
  res : ∀ rs v r w, v.hasTy t = true → f rs v = .ok (r, w) → R r

namespace Mem
variable {m m' : Mem}

/-- A read-modify-write on a block a `tail` call hides: the load's error, the update's, UB or
`Mem.hiddenRead`. -/
theorem rmwHidden_noIll {t : Ty} {R : Val → Prop} {f : Mem.RmwUpd}
    (hf : UpdOk t R f) (p : PPtr) (q : Ptr) (a : Nat) : NoIll (m.rmwHidden t p q a f) := by
  unfold Mem.rmwHidden
  refine NoIll.bind (load_noIll _ _ _) fun v hv => ?_
  refine NoIll.bind (hf.noIll _ v (Mem.load_hasTy hv)) fun ⟨_, w⟩ _ => ?_
  cases w with
  | some _ => exact NoIll.ub _
  | none =>
    dsimp only
    split
    · exact NoIll.ub _
    · exact NoIll.error (by unfold Mem.hiddenRead; trivial)

theorem rmw_noIll {t : Ty} {R : Val → Prop} {f : Mem.RmwUpd}
    (hf : UpdOk t R f) (p : PPtr) (a : Nat) : NoIll (m.rmw t p a f) := by
  unfold Mem.rmw
  refine NoIll.bind (deref_noIll p _ _) fun q _ => ?_
  split
  · exact rmwHidden_noIll hf p q a
  refine NoIll.bind (check_noIll _ _ _ _) fun _ _ => ?_
  refine NoIll.bind (load_noIll _ _ _) fun v hv => ?_
  have ht := Mem.load_hasTy hv
  refine NoIll.bind (hf.noIll _ v ht) fun ⟨r, w⟩ hrw => ?_
  cases w with
  | none => exact NoIll.bind (loadU_noIll _ _ _) fun _ _ => NoIll.pure _
  | some w =>
    exact NoIll.bind (store_noIll (admits_of_hasTy t w (hf.wr _ v r w ht hrw)) _ _)
      fun _ _ => NoIll.bind (loadU_noIll _ _ _) fun _ _ => NoIll.pure _

/-- A read-modify-write's result is the update's on a value of the accessed type, and the frames
are kept. -/
theorem rmw_ok {t : Ty} {p : PPtr} {a : Nat} {f : Mem.RmwUpd}
    {r : Val} (h : m.rmw t p a f = .ok (r, m')) :
    (∃ v w, v.hasTy t = true ∧ f m.fixedOf v = .ok (r, w)) ∧ m'.frames = m.frames := by
  obtain ⟨v, w, hv, hrw, ⟨-, rfl⟩ | ⟨x, -, hs⟩⟩ := Mem.rmw_cases h
  · exact ⟨⟨v, w, Mem.load_hasTy hv, hrw⟩, rfl⟩
  · exact ⟨⟨v, w, Mem.load_hasTy hv, hrw⟩, store_frames hs⟩

end Mem

section
variable {mod : Module} {n : Nat}

/-- **A read-modify-write in `M`** keeps the invariant and gives a result satisfying `R`, for an
update well typed at the accessed type. -/
theorem ST.rmw {t : Ty} {R : Val → Prop} {f : Mem.RmwUpd}
    (hf : UpdOk t R f) (p : PPtr) (a : Nat) :
    ST (Inv mod n) (IR.liftMem (·.rmw t p a f)) (fun r s => R r ∧ Inv mod n s) :=
  ST.liftMem_inv (fun _ _ => Mem.rmw_noIll hf p a) fun s r mm hs h => by
    obtain ⟨⟨v, w, hv, hrw⟩, hfr⟩ := Mem.rmw_ok h
    exact ⟨hf.res _ v r w hv hrw, by rw [hfr, hs.frames]⟩

end

/-! ## The updates -/

theorem cmpxchgEq_noIll {rs : Recs} {t : Ty} {a b : Val} (ht : t = .ptr ∨ ∃ w, t = .int w)
    (ha : a.hasTy t = true) (hb : b.hasTy t = true) : NoIll (cmpxchgEq rs t a b) := by
  rcases ht with rfl | ⟨w, rfl⟩
  · obtain ⟨x, rfl⟩ := Typing.ptr_iff.mp ha
    obtain ⟨y, rfl⟩ := Typing.ptr_iff.mp hb
    unfold cmpxchgEq
    simp only [Val.asPtr_ptr, pure_bind]
    exact ⟨fun e he => by rcases ptrCmpxchgEq_error he with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> trivial⟩
  · obtain ⟨x, rfl⟩ := Typing.int_iff.mp ha
    obtain ⟨y, rfl⟩ := Typing.int_iff.mp hb
    unfold cmpxchgEq
    simp only [Val.asInt_int, pure_bind]
    cases x <;> cases y <;> first | exact NoIll.pure _ | exact NoIll.throw trivial

/-- **`cmpxchg`'s update** at an integer or pointer type `t`, with `cmp` and `new` of type `t`: well
typed, with a result `{ t, i1 }`. -/
theorem cmpxchgUpd_ok {t : Ty} {cmp new : Val} {spurious : Bool} (ht : t = .ptr ∨ ∃ w, t = .int w)
    (hc : cmp.hasTy t = true) (hn : new.hasTy t = true) :
    UpdOk t (fun r => r.hasTy (.struct false [t, .int 1]) = true) (cmpxchgUpd t cmp new spurious) where
  noIll _ v hv := by
    unfold cmpxchgUpd
    exact NoIll.bind (cmpxchgEq_noIll ht hv hc) fun _ _ => NoIll.pure _
  wr _ v r w hv h := by
    unfold cmpxchgUpd at h
    simp only [Except.bind_ok_iff] at h
    obtain ⟨b, -, h⟩ := h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, h⟩ := h
    split at h
    · cases h; exact hn
    · cases h
  res _ v r w hv h := by
    unfold cmpxchgUpd at h
    simp only [Except.bind_ok_iff] at h
    obtain ⟨b, -, h⟩ := h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    simp [Val.hasTy, Val.haveTys, hv]

/-- `recSpaceCheck` raises no `illFormed` (as `Mem.spaceCheck_noIll`). -/
theorem recSpaceCheck_noIll (r : Recs) (sp : AccSpace) (p : PPtr) :
    NoIll (recSpaceCheck r sp p) := by
  unfold recSpaceCheck
  repeat' first
    | exact NoIll.ub _
    | exact NoIll.ok _
    | exact NoIll.error trivial
    | split

/-- **The address-space check keeps an update well typed** (`rmwVia`): it raises UB or
`unsupported`, or runs the update. -/
theorem UpdOk.via {t : Ty} {R : Val → Prop} {f : Mem.RmwUpd} (hf : UpdOk t R f) (sp : AccSpace)
    (p : PPtr) : UpdOk t R (rmwVia sp p f) := by
  unfold rmwVia
  split
  · exact hf
  · exact {
      noIll := fun rs v hv => NoIll.bind (recSpaceCheck_noIll rs _ p) fun _ _ => hf.noIll rs v hv
      wr := fun rs v r w hv h => by
        obtain ⟨_, -, h⟩ := Except.bind_ok_iff.mp h
        exact hf.wr rs v r w hv h
      res := fun rs v r w hv h => by
        obtain ⟨_, -, h⟩ := Except.bind_ok_iff.mp h
        exact hf.res rs v r w hv h }

/-- **An integer `atomicrmw`'s update** (or `xchg`), at an operand type the operation takes, with an
operand of that type: well typed, with a result of type `t`. -/
theorem rmwIntUpd_ok {op : RmwOp} {t : Ty} {v : Val} (hop : op.tyOk t = true)
    (hfp : ¬ (op = .fadd ∨ op = .fsub)) (hv : v.hasTy t = true) :
    UpdOk t (fun r => r.hasTy t = true) (rmwIntUpd op t v) where
  noIll _ old hold := by
    unfold rmwIntUpd
    split
    · exact NoIll.ok _
    · rename_i w _
      obtain ⟨x, rfl⟩ := Typing.int_iff.mp hold
      obtain ⟨y, rfl⟩ := Typing.int_iff.mp hv
      simp only [Val.asInt_int, pure_bind]
      exact NoIll.pure _
    · rename_i h1 h2
      exfalso
      cases op <;> cases t <;> simp_all [RmwOp.tyOk]
  wr _ old r w hold h := by
    unfold rmwIntUpd at h
    split at h
    · cases h; exact hv
    · rename_i w' _
      obtain ⟨x, rfl⟩ := Typing.int_iff.mp hold
      obtain ⟨y, rfl⟩ := Typing.int_iff.mp hv
      simp only [Val.asInt_int, pure, Except.pure] at h
      cases h
      simp
    · exfalso
      cases op <;> cases t <;> simp_all [RmwOp.tyOk]
  res _ old r w hold h := by
    unfold rmwIntUpd at h
    split at h
    · cases h; exact hold
    · obtain ⟨x, rfl⟩ := Typing.int_iff.mp hold
      obtain ⟨y, rfl⟩ := Typing.int_iff.mp hv
      simp only [Val.asInt_int, pure, Except.pure] at h
      cases h
      simp
    · exfalso
      cases op <;> cases t <;> simp_all [RmwOp.tyOk]

/-- **An `atomicrmw fadd`/`fsub`'s update** on format `f`, with an operand of type `f`: well typed,
with a result of type `f`. -/
theorem rmwFpUpd_ok {nd : NanDefault} {op : FBinOp} {f : FTy} {c : Nat} {v : Val}
    (hv : v.hasTy (.fp f) = true) :
    UpdOk (.fp f) (fun r => r.hasTy (.fp f) = true) (rmwFpUpd nd op f c v) where
  noIll _ old hold := by
    obtain ⟨x, rfl⟩ := Typing.fp_iff.mp hold
    obtain ⟨y, rfl⟩ := Typing.fp_iff.mp hv
    unfold rmwFpUpd
    simp only [Val.asInt_int, pure_bind]
    exact NoIll.pure _
  wr _ old r w hold h := by
    obtain ⟨x, rfl⟩ := Typing.fp_iff.mp hold
    obtain ⟨y, rfl⟩ := Typing.fp_iff.mp hv
    unfold rmwFpUpd at h
    simp only [Val.asInt_int, pure, Except.pure] at h
    cases h
    simp [Val.hasTy]
  res _ old r w hold h := by
    obtain ⟨x, rfl⟩ := Typing.fp_iff.mp hold
    obtain ⟨y, rfl⟩ := Typing.fp_iff.mp hv
    unfold rmwFpUpd at h
    simp only [Val.asInt_int, pure, Except.pure] at h
    cases h
    simp [Val.hasTy]

end LLVM2Lean.IR.Sound
