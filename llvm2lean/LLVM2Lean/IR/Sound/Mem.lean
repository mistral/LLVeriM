import LLVM2Lean.IR.Sound.Value
import LLVM2Lean.IR.Sem.MemWf

/-!
# Memory operations raise no `illFormed` (docs: reading a module, "The checker is sound")

For each memory operation a call performs: it fails only with UB, `unsupported`, `oom` or
`stackOverflow` (`NoIll`), given the typing and frame conditions the invariant provides (a typed
stored value; a frame for `alloca`, `stacksave`, `stackrestore`, `ret`); and how it changes the
depth of the frame stack (`frames.length`): `pushFrameB` adds one, `popFrame` removes one, every
other operation keeps it.

The `Mem.Wf` lemmas of the memory operations defined above the memory layer (the budgeted ones,
escapes, the environment's effects, the access policy's writes) are in `IR/Sem/MemWf.lean`, which
this module imports, so that CallKept, Sound's sibling layer, can use them too.
-/

namespace LLVM2Lean.IR.Sound

open LLVM2Lean FVM LLVM2Lean.IR
variable {w : Who}

/-- An `Except` result that is not an `illFormed` failure. -/
structure NoIll {α : Type} (r : Except Outcome α) : Prop where
  out : ∀ e, r = .error e → NotIll e

namespace NoIll
variable {α β : Type}

theorem ok (a : α) : NoIll (.ok a : Except Outcome α) := ⟨fun _ h => by cases h⟩
theorem error {e : Outcome} (h : NotIll e) : NoIll (.error e : Except Outcome α) :=
  ⟨fun _ he => by cases he; exact h⟩
theorem ub (w : String) : NoIll (Mem.ub w : Except Outcome α) := error trivial

theorem bind {x : Except Outcome α} {f : α → Except Outcome β} (hx : NoIll x)
    (hf : ∀ a, x = .ok a → NoIll (f a)) : NoIll (x >>= f) := by
  constructor
  intro e he
  cases hxe : x with
  | ok a => rw [hxe] at he; exact (hf a hxe).out e he
  | error e' => rw [hxe] at he; cases he; exact hx.out _ hxe

theorem pure (a : α) : NoIll (Pure.pure a : Except Outcome α) := ok a

theorem ite {p : Prop} [Decidable p] {x y : Except Outcome α} (hx : p → NoIll x)
    (hy : ¬ p → NoIll y) : NoIll (if p then x else y) := by
  by_cases h : p
  · simp only [h, ↓reduceIte]; exact hx h
  · simp only [h, ↓reduceIte]; exact hy h

theorem throw {e : Outcome} (h : NotIll e) : NoIll (MonadExcept.throw e : Except Outcome α) :=
  error h

theorem map {f : α → β} {x : Except Outcome α} (h : NoIll x) : NoIll (x.map f) := by
  constructor
  intro e he
  cases hx : x with
  | ok a => rw [hx] at he; cases he
  | error e' => rw [hx] at he; cases he; exact h.out _ hx

end NoIll

/-! ## Results of `bind` in `Except` -/

theorem Except.bind_ok_iff {α β ε : Type} {x : Except ε α} {f : α → Except ε β} {b : β} :
    (x >>= f) = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [bind, Except.bind]

namespace Mem
variable {m m' : Mem}

/-! ## Access checks -/

theorem deref_noIll (p : PPtr) (n : Nat := 0) (al : Nat := 1) : NoIll (Mem.deref p n al) := by
  cases p with
  | val => exact NoIll.ok _
  | poison => exact NoIll.ub _
  | noprov a => exact NoIll.error (by unfold Mem.noprovAccess; (repeat' split) <;> trivial)

/-- A bulk operation's refusal of one operand (`Mem.bulkRefusal`) is that refusal or UB. -/
theorem bulkRefusal_noIll {α β : Type} {e : Outcome} {o : Except Outcome α} (he : NotIll e) :
    NoIll (Mem.bulkRefusal e o : Except Outcome β) := by
  unfold Mem.bulkRefusal
  split
  · exact NoIll.error trivial
  · exact NoIll.error trivial
  · exact NoIll.error he

theorem firstUB_notIll {e₁ e₂ : Outcome} (h₁ : NotIll e₁) (h₂ : NotIll e₂) :
    NotIll (Mem.firstUB e₁ e₂) := by
  unfold Mem.firstUB
  split <;> first | trivial | assumption

/-- A mapped check keeps `NoIll`: `Except.map` changes no error. -/
theorem noIll_exceptMap {α β : Type} {f : α → β} {r : Except Outcome α} (h : NoIll r) :
    NoIll (r.map f) := by
  cases r with
  | ok a => exact NoIll.ok _
  | error e => exact NoIll.error (h.out e rfl)

theorem check_noIll (p : Ptr) (n a : Nat) (acc : Mem.Access) : NoIll (m.check p n a acc) := by
  unfold Mem.check
  repeat' first
    | exact NoIll.ub _
    | exact NoIll.ok _
    | exact NoIll.error (by unfold Mem.hiddenRead; trivial)
    | exact NoIll.error (by unfold Mem.reusedRead; trivial)
    | exact NoIll.error (by unfold Mem.zeroSizeAccess; trivial)
    | exact NoIll.error (by unfold Mem.zeroRefusal Mem.zeroSizeAccess; repeat' (first | trivial | split))
    | refine noIll_exceptMap ?_
    | unfold Mem.checkZero
    | split

end Mem

/-- **The record check** (`checkR`): UB or nothing, the state kept. -/
theorem ST.checkR {P : St → Prop} (p : Ptr) (n a : Nat) (acc : Mem.Access) :
    ST P (checkR p n a acc : M _) (fun _ s => P s) := by
  rw [checkR_mem]
  exact ST.memRead fun s hs => by
    cases h : s.mem.check p n a acc with
    | ok k => exact hs
    | error e => exact (Mem.check_noIll (m := s.mem) p n a acc).out e h

/-- **A pointer made dereferenceable** (`Mem.deref`, lifted): UB or nothing, the state kept. -/
theorem ST.derefPtr {P : St → Prop} (p : PPtr) (n : Nat := 0) (al : Nat := 1) :
    ST P (IR.liftExcept (Mem.deref p n al) : M Ptr) (fun _ s => P s) :=
  ST.liftExcept fun s hs => by
    cases h : Mem.deref p n al with
    | ok q => exact hs
    | error e => exact (Mem.deref_noIll p n al).out e h

/-- **The dereferences' UB of a bulk operation** (`Mem.derefsUB`, lifted): UB or nothing, the
state kept. -/
theorem ST.derefsUB {P : St → Prop} (d s : PPtr) (n : Nat) :
    ST P (IR.liftExcept (Mem.derefsUB d s n) : M Unit) (fun _ s => P s) :=
  ST.liftExcept fun st hs => by
    cases h : Mem.derefsUB d s n with
    | ok _ => exact hs
    | error e =>
      unfold Mem.derefsUB at h
      split at h <;> cases h <;> trivial

namespace Mem
variable {m m' : Mem}

theorem load_noIll (t : Ty) (p : PPtr) (a : Nat) : NoIll (m.load t p a) := by
  unfold Mem.load
  refine NoIll.bind (deref_noIll p _ _) fun q _ => ?_
  dsimp only
  split
  · exact NoIll.bind (check_noIll _ _ _ _) fun _ _ => NoIll.pure _
  · exact NoIll.bind (NoIll.throw trivial) fun _ h => by cases h

/-- The load the semantics runs fails with `load`'s errors or its refusal, never ill-formed. -/
theorem loadU_noIll (t : Ty) (p : PPtr) (a : Nat) : NoIll (m.loadU t p a) := by
  rcases Mem.loadU_cases m t p a with h | ⟨h | h, -⟩ <;> rw [h]
  · exact load_noIll t p a
  · exact NoIll.error (by unfold Mem.unspecRead; trivial)
  · exact NoIll.error (by unfold Mem.addrRead; trivial)

theorem store_noIll {t : Ty} {v : Val} (hv : t.admits v = true) (p : PPtr) (a : Nat) :
    NoIll (m.store t p v a) := by
  unfold Mem.store
  refine NoIll.bind (deref_noIll p _ _) fun q _ => ?_
  dsimp only
  split
  · exact NoIll.bind (check_noIll _ _ _ _) fun _ _ => NoIll.pure _
  · exact NoIll.bind (NoIll.throw trivial) fun _ h => by cases h

theorem spaceCheck_noIll (sp : AccSpace) (p : PPtr) : NoIll (m.spaceCheck sp p) := by
  unfold Mem.spaceCheck
  repeat' first
    | exact NoIll.ub _
    | exact NoIll.ok _
    | exact NoIll.error trivial
    | split

theorem loadVia_noIll (sp : AccSpace) (t : Ty) (p : PPtr) (a : Nat) : NoIll (m.loadVia sp t p a) := by
  rw [Mem.loadVia_eq]; exact NoIll.bind (spaceCheck_noIll sp p) fun _ _ => load_noIll t p a

theorem loadViaU_noIll (sp : AccSpace) (t : Ty) (p : PPtr) (a : Nat) :
    NoIll (m.loadViaU sp t p a) := by
  rw [Mem.loadViaU_eq]; exact NoIll.bind (spaceCheck_noIll sp p) fun _ _ => loadU_noIll t p a

theorem storeVia_noIll {t : Ty} {v : Val} (hv : t.admits v = true) (sp : AccSpace) (p : PPtr)
    (a : Nat) : NoIll (m.storeVia sp t p v a) := by
  rw [Mem.storeVia_eq]; exact NoIll.bind (spaceCheck_noIll sp p) fun _ _ => store_noIll hv p a

theorem store_frames {t : Ty} {p : PPtr} {v : Val} {a : Nat} (h : m.store t p v a = .ok m') :
    m'.frames = m.frames := by
  unfold Mem.store at h
  simp only [Except.bind_ok_iff] at h
  obtain ⟨q, -, h⟩ := h
  by_cases hs : t.storable = true <;> by_cases ha : t.admits v = true <;>
    simp [hs, ha, Except.bind_ok_iff, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  obtain ⟨k, -, rfl⟩ := h; rfl

/-! ## Allocation and frames -/

theorem alloc_noIll (size align : Nat) (kind : Kind) (live : Live) (c : Nat) {u l : Bool}
    {sp : AddrSpace} : NoIll (m.alloc size align kind live c u l sp) := by
  unfold Mem.alloc; split
  · exact NoIll.ok _
  · exact NoIll.error trivial

theorem alloc_frames {size align : Nat} {kind : Kind} {live : Live} {c : Nat} {u l : Bool}
    {sp : AddrSpace} {p : Ptr} (h : m.alloc size align kind live c u l sp = .ok (p, m')) :
    m'.frames = m.frames := by
  unfold Mem.alloc at h; split at h
  · cases h; rfl
  · cases h

theorem alloca_noIll (hf : m.frames ≠ []) (size align : Nat) (d : Bool) (c : Nat) :
    NoIll (m.alloca size align d c) := by
  unfold Mem.alloca
  split
  · exact absurd ‹_› hf
  · refine NoIll.ite (fun _ => NoIll.ub _) fun _ => ?_
    exact NoIll.bind (alloc_noIll _ _ _ _ _) fun _ _ => NoIll.pure _

theorem alloca_frames {size align : Nat} {d : Bool} {c : Nat} {p : Ptr}
    (h : m.alloca size align d c = .ok (p, m')) : m'.frames.length = m.frames.length := by
  unfold Mem.alloca at h
  split at h
  · cases h
  · rename_i fr frs hfr
    split at h
    · cases h
    · simp only [Except.bind_ok_iff] at h
      obtain ⟨⟨p₁, m₁⟩, h1, h2⟩ := h
      cases h2
      simp [hfr]

theorem charge_noIll (B : Option Nat) (n : Nat) : NoIll (m.charge B n) := by
  unfold Mem.charge; split
  · exact NoIll.ok _
  · exact NoIll.error trivial

theorem charge_frames {B : Option Nat} {n : Nat} (h : m.charge B n = .ok m') :
    m'.frames = m.frames := by
  unfold Mem.charge at h; split at h
  · cases h; rfl
  · cases h

theorem pushFrameB_noIll (cfg : SemCfg) (f : Nat) : NoIll (m.pushFrameB cfg f) :=
  charge_noIll ..

theorem pushFrameB_frames {cfg : SemCfg} {f : Nat} (h : m.pushFrameB cfg f = .ok m') :
    m'.frames.length = m.frames.length + 1 := by
  unfold Mem.pushFrameB at h
  rw [charge_frames h]; simp [Mem.pushFrame]

theorem popFrame_noIll (hf : m.frames ≠ []) : NoIll m.popFrame := by
  unfold Mem.popFrame; split
  · exact absurd ‹_› hf
  · exact NoIll.ok _

theorem popFrame_frames (h : m.popFrame = .ok m') : m'.frames.length + 1 = m.frames.length := by
  unfold Mem.popFrame at h; split at h
  · cases h
  · rename_i fr frs hfr; cases h; simp [hfr]

theorem foldl_hidden_frames (bs : List BlockId) (hid : Bool) : ∀ (m : Mem),
    (bs.foldl (fun m b => m.modifyMeta b fun k => { k with hidden := hid }) m).frames = m.frames := by
  induction bs with
  | nil => intro m; rfl
  | cons b bs ih => intro m; simp only [List.foldl_cons]; rw [ih]; rfl

@[simp] theorem setFrameHidden_frames (hid : Bool) : (m.setFrameHidden hid).frames = m.frames := by
  unfold Mem.setFrameHidden; split
  · rfl
  · exact foldl_hidden_frames _ _ _

@[simp] theorem setNoModRef_frames (bs : List BlockId) (v : Bool) :
    (m.setNoModRef bs v).frames = m.frames := by
  unfold Mem.setNoModRef
  induction bs generalizing m with
  | nil => rfl
  | cons b bs ih => simp only [List.foldl_cons]; rw [ih]; rfl

theorem stacksave_noIll (hf : m.frames ≠ []) (c : Nat) : NoIll (m.stacksave c) := by
  unfold Mem.stacksave
  refine NoIll.bind (alloca_noIll hf _ _ _ _) fun pm h => ?_
  obtain ⟨p, m₁⟩ := pm
  have := alloca_frames h
  dsimp only
  cases hfr : m₁.frames with
  | nil => rw [hfr] at this; exact absurd (List.length_eq_zero_iff.mp this.symm) hf
  | cons fr frs => exact NoIll.pure _

theorem stacksave_frames {c : Nat} {p : Ptr} (h : m.stacksave c = .ok (p, m')) :
    m'.frames.length = m.frames.length := by
  unfold Mem.stacksave at h
  simp only [Except.bind_ok_iff] at h
  obtain ⟨⟨p₁, m₁⟩, h1, h2⟩ := h
  rw [← alloca_frames h1]
  split at h2
  · rename_i fr frs hfr; cases h2; simp only at hfr; simp [hfr]
  · cases h2

theorem stackrestore_noIll (hf : m.frames ≠ []) (tok : PPtr) : NoIll (m.stackrestore tok) := by
  constructor; intro e he
  unfold Mem.stackrestore at he
  cases tok with
  | val t =>
    cases hfr : m.frames with
    | nil => exact absurd hfr hf
    | cons fr frs =>
      simp only [hfr, pure_bind] at he
      split at he
      · simp [pure, Except.pure] at he
      · cases he; trivial
  | noprov _ => simp [bind, Except.bind] at he; subst he; trivial
  | poison => simp [bind, Except.bind] at he; subst he; trivial

theorem stackrestore_frames {tok : PPtr} (h : m.stackrestore tok = .ok m') :
    m'.frames.length = m.frames.length := by
  unfold Mem.stackrestore at h
  cases tok with
  | val t =>
    cases hfr : m.frames with
    | nil => simp [hfr, pure_bind] at h
    | cons fr frs =>
      simp only [hfr, pure_bind] at h
      split at h
      · simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; simp
      · cases h
  | noprov _ => simp [bind, Except.bind] at h
  | poison => simp [bind, Except.bind] at h

theorem lifetime_noIll (start : Bool) (p : PPtr) : NoIll (m.lifetime start p) := by
  unfold Mem.lifetime
  repeat' first
    | exact NoIll.ub _
    | exact NoIll.ok _
    | exact NoIll.error trivial
    | split

theorem lifetime_frames {start : Bool} {p : PPtr} (h : m.lifetime start p = .ok m') :
    m'.frames = m.frames := by
  unfold Mem.lifetime at h
  repeat' (split at h)
  all_goals first | (cases h; done) | (cases h; simp [Mem.setLive]) | skip

/-! ## Bulk operations -/

theorem memcpy_noIll (d s : PPtr) (n : Nat) : NoIll (m.memcpy d s n) := by
  unfold Mem.memcpy
  split
  · exact NoIll.ok _
  split
  · constructor; intro e he
    rename_i d' s' _ _
    cases hkd : m.check d' n 1 .write with
    | error e' =>
      simp [hkd, bind, Except.bind] at he; subst he; exact (check_noIll _ _ _ _).out _ hkd
    | ok kd =>
      cases hks : m.copySrc kd d' s' n with
      | error e' =>
        simp [hkd, hks, bind, Except.bind] at he; subst he
        rcases Mem.copySrc_error hks with hc | ⟨_, rfl⟩
        · exact (check_noIll _ _ _ _).out _ hc
        · trivial
      | ok ks =>
        simp only [hks, hkd, bind, Except.bind] at he
        repeat' split at he
        all_goals first | (cases he; trivial) | (simp [pure, Except.pure] at he) | skip
  · rename_i hd _
    exact bulkRefusal_noIll ((deref_noIll d _ _).out _ hd)
  · rename_i hs
    exact bulkRefusal_noIll ((deref_noIll s _ _).out _ hs)
  · rename_i hd hs
    exact NoIll.error (firstUB_notIll ((deref_noIll d _ _).out _ hd) ((deref_noIll s _ _).out _ hs))

theorem memmove_noIll (d s : PPtr) (n : Nat) : NoIll (m.memmove d s n) := by
  unfold Mem.memmove
  split
  · exact NoIll.ok _
  split
  · constructor; intro e he
    rename_i d' s' _ _
    cases hkd : m.check d' n 1 .write with
    | error e' =>
      simp [hkd, bind, Except.bind] at he; subst he; exact (check_noIll _ _ _ _).out _ hkd
    | ok kd =>
      cases hks : m.check s' n 1 .read with
      | error e' =>
        simp [hkd, hks, bind, Except.bind] at he; subst he; exact (check_noIll _ _ _ _).out _ hks
      | ok ks => simp [hks, hkd, bind, Except.bind, pure, Except.pure] at he
  · rename_i hd _
    exact bulkRefusal_noIll ((deref_noIll d _ _).out _ hd)
  · rename_i hs
    exact bulkRefusal_noIll ((deref_noIll s _ _).out _ hs)
  · rename_i hd hs
    exact NoIll.error (firstUB_notIll ((deref_noIll d _ _).out _ hd) ((deref_noIll s _ _).out _ hs))

theorem memset_noIll (d : PPtr) (v : PVal 8) (n : Nat) : NoIll (m.memset d v n) := by
  constructor; intro e he
  unfold Mem.memset at he
  by_cases hn : n = 0
  · simp [hn, pure, Except.pure] at he
  simp only [hn, ↓reduceIte] at he
  cases hd : Mem.deref d n 1 with
  | error e' => simp [hd, bind, Except.bind] at he; subst he; exact (deref_noIll d _ _).out _ hd
  | ok d' =>
    cases hkd : m.check d' n 1 .write with
    | error e' =>
      simp [hd, hkd, bind, Except.bind] at he; subst he; exact (check_noIll _ _ _ _).out _ hkd
    | ok kd => simp [hd, hkd, bind, Except.bind, pure, Except.pure] at he

/-- The bulk operations write bytes only. -/
theorem memcpy_frames {d s : PPtr} {n : Nat} (h : m.memcpy d s n = .ok m') :
    m'.frames = m.frames := by
  by_cases hn : n = 0
  · subst hn; cases h; rfl
  obtain ⟨d', s', rfl, rfl⟩ := Mem.memcpy_ok_val h hn
  obtain ⟨ks, kd, -, -, -, -, rfl⟩ := Mem.memcpy_eq_ok h hn
  simp

theorem memmove_frames {d s : PPtr} {n : Nat} (h : m.memmove d s n = .ok m') :
    m'.frames = m.frames := by
  by_cases hn : n = 0
  · subst hn; cases h; rfl
  obtain ⟨d', s', rfl, rfl⟩ := Mem.memmove_ok_val h hn
  obtain ⟨ks, kd, -, -, rfl⟩ := Mem.memmove_eq_ok h hn
  simp

theorem memset_frames {d : PPtr} {v : PVal 8} {n : Nat} (h : m.memset d v n = .ok m') :
    m'.frames = m.frames := by
  unfold Mem.memset at h
  by_cases hn : n = 0
  · simp [hn, pure, Except.pure] at h; subst h; rfl
  simp only [hn, ↓reduceIte] at h
  cases hd : Mem.deref d n 1 <;> simp [hd, bind, Except.bind] at h
  rename_i d'
  cases hkd : m.check d' n 1 .write <;> simp [hkd, pure, Except.pure] at h
  subst h; simp

theorem byvalBytes_noIll (src : PPtr) (n a : Nat) : NoIll (m.byvalBytes src n a) := by
  constructor; intro e he
  unfold Mem.byvalBytes at he
  by_cases hn : n = 0
  · simp [hn, pure, Except.pure] at he
  simp only [hn, ↓reduceIte] at he
  cases hd : Mem.deref src n a with
  | error e' => simp [hd, bind, Except.bind] at he; subst he; exact (deref_noIll src _ _).out _ hd
  | ok s' =>
    cases hk : m.check s' n a .read with
    | error e' =>
      simp [hd, hk, bind, Except.bind] at he; subst he; exact (check_noIll _ _ _ _).out _ hk
    | ok k => simp [hd, hk, bind, Except.bind, pure, Except.pure] at he

theorem allocCopy_noIll (size align : Nat) (bs : List Byte) (c : Nat) :
    NoIll (m.allocCopy size align bs c) := by
  unfold Mem.allocCopy
  exact NoIll.bind (alloc_noIll _ _ _ _ _) fun _ _ => NoIll.pure _

theorem allocCopy_frames {size align : Nat} {bs : List Byte} {c : Nat} {p : Ptr}
    (h : m.allocCopy size align bs c = .ok (p, m')) : m'.frames = m.frames := by
  unfold Mem.allocCopy at h
  simp only [Except.bind_ok_iff] at h
  obtain ⟨⟨p₁, m₁⟩, h1, h2⟩ := h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h2
  obtain ⟨rfl, rfl⟩ := h2
  simp [alloc_frames h1]

@[simp] theorem poisonFrom_frames (b : BlockId) (o : Nat) : (m.poisonFrom b o).frames = m.frames := by
  unfold Mem.poisonFrom; split <;> rfl

@[simp] theorem poisonRange_frames (b : BlockId) (o n : Nat) :
    (m.poisonRange b o n).frames = m.frames := rfl

theorem foldl_poisonRange_frames (b : BlockId) : ∀ (rs : List (Nat × Nat)) (m : Mem),
    (rs.foldl (fun m (oc : Nat × Nat) => m.poisonRange b oc.1 oc.2) m).frames = m.frames
  | [], _ => rfl
  | _ :: rs, _ => (foldl_poisonRange_frames b rs _).trans (poisonRange_frames ..)

@[simp] theorem poisonArg_frames (n : Option Nat) (v : Val) : (m.poisonArg n v).frames = m.frames := by
  unfold Mem.poisonArg
  repeat' split
  all_goals first | exact foldl_poisonRange_frames _ _ _ | simp

@[simp] theorem freeCopy_frames (v : Val) : (m.freeCopy v).frames = m.frames := by
  unfold Mem.freeCopy; split <;> simp

@[simp] theorem setHidden_frames (b : BlockId) (h : Bool) : (m.setHidden b h).frames = m.frames := rfl

@[simp] theorem escape_frames (b : BlockId) : (m.escape b).frames = m.frames := rfl

@[simp] theorem setLive_frames (b : BlockId) (l : Live) : (m.setLive b l).frames = m.frames := rfl

end Mem

/-! ## Memory operations in `M`, under the invariant -/

section
variable {mod : Module} {n k : Nat} {α : Type}

/-- A memory update that raises no `illFormed` and leaves `k` frames. -/
theorem ST.memWrite_inv {f : Mem → Except Outcome Mem}
    (hn : ∀ s, Inv mod n s → NoIll (f s.mem))
    (hf : ∀ s mm, Inv mod n s → f s.mem = .ok mm → mm.frames.length = k) :
    ST (Inv mod n) (IR.memWrite f) (fun _ s => Inv mod k s) :=
  ST.memWrite fun s hs => by
    cases h : f s.mem with
    | ok mm => exact ⟨hs.ok.setMem mm, by simpa using hf s mm hs h⟩
    | error e => exact (hn s hs).out e h

/-- A memory operation with a result that raises no `illFormed` and leaves `k` frames. -/
theorem ST.liftMem_inv {f : Mem → Except Outcome (α × Mem)} {R : α → Prop}
    (hn : ∀ s, Inv mod n s → NoIll (f s.mem))
    (hf : ∀ s a mm, Inv mod n s → f s.mem = .ok (a, mm) → R a ∧ mm.frames.length = k) :
    ST (Inv mod n) (IR.liftMem f) (fun a s => R a ∧ Inv mod k s) :=
  ST.liftMem fun s hs => by
    cases h : f s.mem with
    | ok p =>
      obtain ⟨a, mm⟩ := p
      have := hf s a mm hs h
      exact ⟨this.1, hs.ok.setMem mm, by simpa using this.2⟩
    | error e => exact (hn s hs).out e h

/-- A memory read raises no `illFormed` when the operation does not. -/
theorem ST.memRead_inv {f : Mem → Except Outcome α} {R : α → Prop}
    (hn : ∀ s, Inv mod n s → NoIll (f s.mem)) (hr : ∀ s a, Inv mod n s → f s.mem = .ok a → R a) :
    ST (Inv mod n) (IR.memRead f) (fun a s => R a ∧ Inv mod n s) :=
  ST.memRead fun s hs => by
    cases h : f s.mem with
    | ok a => exact ⟨hr s a hs h, hs⟩
    | error e => exact (hn s hs).out e h

/-- A memory update that cannot fail and keeps the frames. -/
theorem ST.memWrite_ok {f : Mem → Mem} (hf : ∀ mm, (f mm).frames.length = mm.frames.length) :
    ST (Inv mod n) (IR.memWrite fun mm => .ok (f mm)) (fun _ s => Inv mod n s) :=
  ST.memWrite_inv (fun _ _ => NoIll.ok _) fun s mm hs h => by
    cases h; rw [hf]; exact hs.frames

end

end LLVM2Lean.IR.Sound

/-! ## The environment's memory effect, as a step runs it (`envEffects`)

Its pieces' `Mem.Wf` lemmas (`Wf.envEscape`, `Wf.havocAll`, `Wf.envFrees`, `Wf.envApply`, …) are in
`IR/Sem/MemWf.lean`; here they are put together as a state triple, which raises no `illFormed`
(`ST.envEffects_wf`). -/

namespace LLVM2Lean.IR.Sound
open LLVM2Lean FVM LLVM2Lean.IR

theorem ST.chooseEnvs {P : St → Prop} (hb : ∀ s, P s → P (HasTicks.bump s .env)) :
    ∀ n, ST P (chooseEnvs n) (fun l s => l.length = n ∧ P s)
  | 0 => by unfold IR.chooseEnvs; exact ST.pure _ fun _ h => ⟨rfl, h⟩
  | n + 1 => by
    unfold IR.chooseEnvs
    refine (ST.chooseEnv.post fun _ s ⟨s₀, h, hs⟩ => hs ▸ hb s₀ h).bind fun c => ?_
    exact (ST.chooseEnvs hb n).bind fun l => ST.pure _ fun _ ⟨h1, h2⟩ => ⟨by simp [h1], h2⟩

theorem closeFrom_noIll {live : Nat → Bool} :
    ∀ (fuel : Nat) (m : Mem) (lim : Option Nat) (work : List BlockId),
    NoIll (m.closeFrom live lim fuel work)
  | _, m, _, [] => by unfold Mem.closeFrom; exact NoIll.ok _
  | 0, m, _, _ :: _ => by unfold Mem.closeFrom; exact NoIll.error trivial
  | fuel + 1, m, lim, c :: work => by
    unfold Mem.closeFrom
    split
    · exact NoIll.error trivial
    · exact closeFrom_noIll fuel _ _ _

/-- **The environment's memory effect keeps `Mem.Wf`** (`envEffects`): escape, then havoc of the
candidate blocks with one answer per byte, then frees of heap blocks. -/
theorem ST.envEffects_wf {a : FnAttrs} {args held frags roots scan : List BlockId}
    {live : Nat → Bool} {lim : Option Nat} :
    ST (fun s => s.mem.Wf) (envEffects a args held frags roots scan live lim)
      (fun _ s => s.mem.Wf) := by
  unfold IR.envEffects
  refine ST.getMem.bind fun mm => ?_
  refine (ST.liftExcept (P := fun s => mm = s.mem ∧ s.mem.Wf) (Q := fun m₁ s => m₁.Wf) fun s hs => ?_).bind fun m₁ => ?_
  · obtain ⟨rfl, hw⟩ := hs
    cases he : s.mem.envEscape live lim roots scan with
    | error e => exact (closeFrom_noIll _ _ _ _).out e he
    | ok m₁ => exact hw.envEscape he
  refine ST.pure_pre (P := fun _ => True) (fun hw₁ => ?_) |>.pre fun s h => ⟨h, trivial⟩
  refine (?_ : ST (fun _ => True) (envGuard lim _) (fun _ _ => True)).bind fun _ => ?_
  · unfold IR.envGuard; split
    · exact ST.unsupported _
    · exact ST.pure _ fun _ _ => trivial
  refine (ST.mapM_list (fun _ => True) (fun bn cs => cs.length = bn.2) fun bn _ =>
    (ST.chooseEnvs (P := fun _ => True) (fun _ _ => trivial) bn.2)).bind fun ans => ?_
  refine ST.pure_pre (P := fun _ => True) (fun hans => ?_) |>.pre fun s h => ⟨h.1, trivial⟩
  refine (ST.mapM_list (fun _ => True) (fun _ _ => True) fun _ _ =>
    (ST.chooseEnv.post fun _ _ _ => ⟨trivial, trivial⟩)).bind fun fs => ?_
  exact ST.setMem fun _ _ => hw₁.envApply fun x hx => Nat.le_of_eq (ListRel.mem_zip hans hx)

end LLVM2Lean.IR.Sound
