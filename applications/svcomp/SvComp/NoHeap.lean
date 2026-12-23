import SvComp.Adapter
import LLVM2Lean.IR.Spec.Run

/-!
# No heap block and no exit handler, at every step of the admitted fragment

`ValidMemSafety` (`SvComp/Adapter.lean`) asks for `NoHeap` at every machine prefix, and a run's
result is the entry function's only once exit processing finds no handler. Both are facts about
two parts of the state that no primitive of the admitted fragment can move:

* **the heap kinds** (`heapKinds`): the kinds of the heap blocks, in block order. Only `malloc`,
  `calloc`, `realloc`, `new` and the C++ runtime's exception allocation create a heap block
  (`Mem.malloc`), and none of them is reachable: admission (`SvComp.admitModule`) allows the built-ins
  `free`, `abort`, `exit`, `memcpy`, `memmove`, `memset`, `memcmp` and `strlen` only. Every other
  memory operation keeps each block's kind and appends only stack, global, constant or code blocks
  (`llvm.stacksave` a zero-size stack token, `Mem.hk_stacksave`).
* **the exit handlers** (`St.atexit.handlers`): only `__cxa_atexit` registers one (`Eh.atexit`),
  which admission rejects.

`Tracked s := (heapKinds s.mem, s.atexit.handlers)` is the projection. Every primitive a defined
function's frame runs keeps it (`tk_fnStep`, `tk_fnResume`, `tk_init`), and so does module
initialisation (`tk_initModule`). The walk is the one of `IR/Spec/Run.lean` (`keeps`), extended
with a lemma per memory operation and one per request (`tk_access`: every request but `malloc`,
`calloc` and `realloc`, which only the environment makes). The environment steps are in
`SvComp/BigStep.lean`, which knows which declarations are admitted.
-/

open Std.WP Lean.Order

namespace SvComp

open LLVM2Lean FVM LLVM2Lean.IR

/-! ## Heap kinds -/

/-- A block of the heap: allocated by `malloc`, `new` or the C++ runtime. -/
def Kind.isHeap : Kind → Bool
  | .heap _ => true
  | _ => false

/-- The kinds of the heap blocks of a memory, in block order. -/
def heapKinds (m : Mem) : List Kind := (m.blocks.toList.map (·.kind)).filter Kind.isHeap

/-- The part of the state no primitive of the admitted fragment moves. -/
def Tracked (s : St) : List Kind × List (Val × Val) := (heapKinds s.mem, s.atexit.handlers)

theorem noHeap_iff (s : St) : NoHeap s ↔ heapKinds s.mem = [] := by
  simp only [NoHeap, heapKinds, List.filter_eq_nil_iff, List.mem_map]
  constructor
  · rintro h _ ⟨k, hk, rfl⟩
    cases hkind : k.kind with
    | heap fam => exact absurd hkind (h k hk fam)
    | _ => simp [Kind.isHeap]
  · intro h k hk fam hkind
    have := h k.kind ⟨k, hk, rfl⟩
    simp [hkind, Kind.isHeap] at this

theorem list_map_modify {α β : Type} (g : α → β) (f : α → α) (hf : ∀ a, g (f a) = g a) :
    ∀ (l : List α) (i : Nat), (l.modify i f).map g = l.map g := by
  intro l
  induction l with
  | nil => intro i; simp
  | cons a l ih => intro i; cases i <;> simp_all

namespace Mem

variable {mm mm' : Mem}

theorem hk_modifyMeta (mm : Mem) (b : BlockId) {f : BlockMeta → BlockMeta}
    (hf : ∀ k, (f k).kind = k.kind) : heapKinds (mm.modifyMeta b f) = heapKinds mm := by
  simp only [heapKinds, Mem.modifyMeta, Array.toList_modify, list_map_modify (fun k : BlockMeta => k.kind) _ hf]

theorem hk_setLive (mm : Mem) (b : BlockId) (l : Live) :
    heapKinds (mm.setLive b l) = heapKinds mm :=
  hk_modifyMeta mm b fun _ => rfl

theorem hk_freeAll (mm : Mem) (bs : List BlockId) : heapKinds (mm.freeAll bs) = heapKinds mm := by
  unfold Mem.freeAll
  induction bs generalizing mm with
  | nil => rfl
  | cons b bs ih => rw [List.foldl_cons, ih, hk_setLive]

theorem hk_endAll (mm : Mem) (bs : List BlockId) : heapKinds (mm.endAll bs) = heapKinds mm := by
  unfold Mem.endAll
  induction bs generalizing mm with
  | nil => rfl
  | cons b bs ih => rw [List.foldl_cons, ih, hk_setLive]

theorem hk_escape (mm : Mem) (b : BlockId) : heapKinds (mm.escape b) = heapKinds mm :=
  hk_modifyMeta mm b fun _ => rfl

theorem hk_setHidden (mm : Mem) (b : BlockId) (h : Bool) :
    heapKinds (mm.setHidden b h) = heapKinds mm :=
  hk_modifyMeta mm b fun _ => rfl

theorem hk_writeBytes (mm : Mem) (b : BlockId) (o : Nat) (bs : List Byte) :
    heapKinds (mm.writeBytes b o bs) = heapKinds mm := rfl

theorem hk_of_blocks (h : mm'.blocks = mm.blocks) : heapKinds mm' = heapKinds mm := by
  simp only [heapKinds, h]

/-- Appending a block that is not on the heap. -/
theorem hk_push (mm : Mem) {k : BlockMeta} (hk : Kind.isHeap k.kind = false)
    (h : mm'.blocks = mm.blocks.push k) : heapKinds mm' = heapKinds mm := by
  simp [heapKinds, h, List.filter_append, hk]

theorem hk_alloc {size align c : Nat} {kind : Kind} {live : Live} {u l : Bool} {sp : AddrSpace}
    {r : Region} {cp : Bool} {p : Ptr} (hk : Kind.isHeap kind = false)
    (h : mm.alloc size align kind live c u l sp r cp = .ok (p, mm')) :
    heapKinds mm' = heapKinds mm := by
  obtain ⟨x, -, -, rfl⟩ := Mem.alloc_eq_ok h
  exact hk_push mm hk rfl

theorem hk_alloca {size align c : Nat} {d : Bool} {p : Ptr}
    (h : mm.alloca size align d c = .ok (p, mm')) : heapKinds mm' = heapKinds mm := by
  obtain ⟨fr, frs, x, -, -, -, -, rfl⟩ := Mem.alloca_eq_ok h
  exact hk_push mm (by rfl) rfl

theorem hk_charge {B : Option Nat} {n : Nat} (h : Mem.charge B n mm = .ok mm') :
    heapKinds mm' = heapKinds mm := by
  unfold Mem.charge at h
  split at h
  · cases h; rfl
  · cases h

theorem hk_allocaB {cfg : SemCfg} {st : Bool} {size align : Nat} {d : Bool} {c : Nat} {p : Ptr}
    (h : mm.allocaB cfg st size align d c = .ok (p, mm')) : heapKinds mm' = heapKinds mm := by
  simp only [Mem.allocaB, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i m₁ hm₁
    exact (hk_alloca h).trans (hk_charge hm₁)

theorem hk_pushFrameB {cfg : SemCfg} {f : Nat} (h : mm.pushFrameB cfg f = .ok mm') :
    heapKinds mm' = heapKinds mm :=
  (hk_charge h).trans rfl

theorem hk_popFrame (h : mm.popFrame = .ok mm') : heapKinds mm' = heapKinds mm := by
  unfold Mem.popFrame at h
  split at h
  · cases h
  · cases h; exact (hk_of_blocks rfl).trans (hk_endAll mm _)

theorem hk_foldl_hidden (bs : List BlockId) (hid : Bool) : ∀ mm : Mem,
    heapKinds (bs.foldl (fun m b => m.modifyMeta b fun k => { k with hidden := hid }) mm) =
      heapKinds mm := by
  induction bs with
  | nil => intro; rfl
  | cons b bs ih =>
    intro mm
    rw [List.foldl_cons, ih]
    exact hk_modifyMeta _ _ fun _ => rfl

theorem hk_setNoModRef (mm : Mem) (bs : List BlockId) (v : Bool) :
    heapKinds (mm.setNoModRef bs v) = heapKinds mm := by
  induction bs generalizing mm with
  | nil => rfl
  | cons b bs ih =>
    rw [Mem.setNoModRef, List.foldl_cons, ← Mem.setNoModRef, ih]
    exact hk_modifyMeta _ _ fun _ => rfl

theorem hk_setFrameHidden (mm : Mem) (h : Bool) :
    heapKinds (mm.setFrameHidden h) = heapKinds mm := by
  unfold Mem.setFrameHidden
  split
  · rfl
  · exact hk_foldl_hidden _ _ _

theorem hk_stacksave {c : Nat} {p : Ptr} (h : mm.stacksave c = .ok (p, mm')) :
    heapKinds mm' = heapKinds mm := by
  simp only [Mem.stacksave, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i r hr
    obtain ⟨p₀, m₀⟩ := r
    dsimp only at h
    split at h
    · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact (hk_of_blocks (mm := m₀) rfl).trans (hk_alloca hr)
    · cases h

theorem hk_stackrestore {tok : PPtr} (h : mm.stackrestore tok = .ok mm') :
    heapKinds mm' = heapKinds mm := by
  unfold Mem.stackrestore at h
  cases tok with
  | val t =>
    simp only [bind, Except.bind, pure, Except.pure] at h
    cases hf : mm.frames with
    | nil => rw [hf] at h; cases h
    | cons fr frs =>
      rw [hf] at h
      dsimp only at h
      split at h
      · simp only [Except.ok.injEq] at h
        subst h
        exact (hk_of_blocks rfl).trans (hk_endAll mm _)
      · cases h
  | noprov _ => cases h
  | poison => cases h

theorem hk_lifetime {start : Bool} {p : PPtr} (h : mm.lifetime start p = .ok mm') :
    heapKinds mm' = heapKinds mm := by
  unfold Mem.lifetime at h
  split at h
  · cases h; rfl
  · cases h
  · split at h
    · split at h
      · split at h
        · split at h
          · cases h; exact (hk_of_blocks rfl).trans (hk_setLive mm _ _)
          · cases h
        · cases h; exact hk_setLive mm _ _
      · split at h
        · split at h
          · cases h
          · cases h; rfl
        · cases h
    · cases h

theorem hk_free {fam : Fam} {p : PPtr} (h : mm.free fam p = .ok mm') :
    heapKinds mm' = heapKinds mm := by
  unfold Mem.free at h
  split at h
  · cases h
  · split at h
    · cases h; rfl
    · cases h
  · split at h
    · cases h; rfl
    · split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · cases h; exact hk_setLive mm _ _

theorem hk_store {t : Ty} {p : PPtr} {v : Val} {a : Nat} (h : mm.store t p v a = .ok mm') :
    heapKinds mm' = heapKinds mm := by
  obtain ⟨q, k, -, -, -, -, rfl⟩ := Mem.store_eq_ok h
  rfl

theorem hk_storeVia {sp : AccSpace} {t : Ty} {p : PPtr} {v : Val} {a : Nat}
    (h : mm.storeVia sp t p v a = .ok mm') : heapKinds mm' = heapKinds mm := by
  unfold Mem.storeVia at h
  split at h
  · exact hk_store h
  · simp only [bind, Except.bind] at h
    split at h
    · cases h
    · exact hk_store h

/-- A read-modify-write is a `load` and, when its update asks, a `store` (`Mem.rmw_cases`). -/
theorem hk_rmw {t : Ty} {p : PPtr} {a : Nat} {f : Mem.RmwUpd} {r : Val}
    (h : mm.rmw t p a f = .ok (r, mm')) : heapKinds mm' = heapKinds mm := by
  obtain ⟨v, w, -, -, hw⟩ := Mem.rmw_cases h
  rcases hw with ⟨-, rfl⟩ | ⟨x, -, hx⟩
  · rfl
  · exact hk_store hx

theorem hk_memcpy {d s : PPtr} {n : Nat} (h : mm.memcpy d s n = .ok mm') :
    heapKinds mm' = heapKinds mm := by
  by_cases hn : n = 0
  · subst hn; cases h; rfl
  obtain ⟨d', s', rfl, rfl⟩ := Mem.memcpy_ok_val h hn
  obtain ⟨ks, kd, -, -, -, -, rfl⟩ := Mem.memcpy_eq_ok h hn
  rfl

theorem hk_memmove {d s : PPtr} {n : Nat} (h : mm.memmove d s n = .ok mm') :
    heapKinds mm' = heapKinds mm := by
  by_cases hn : n = 0
  · subst hn; cases h; rfl
  obtain ⟨d', s', rfl, rfl⟩ := Mem.memmove_ok_val h hn
  obtain ⟨ks, kd, -, -, rfl⟩ := Mem.memmove_eq_ok h hn
  rfl

theorem hk_memset {d : PPtr} {v : PVal 8} {n : Nat} (h : mm.memset d v n = .ok mm') :
    heapKinds mm' = heapKinds mm := by
  unfold Mem.memset at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h; rfl
  repeat' (first | (split at h <;> try cases h) | (cases h; rfl))
  all_goals first | rfl | (cases h; rfl)

theorem hk_allocGlobal {size align c : Nat} {ro u : Bool} {sp : AddrSpace} {r : Region} {p : Ptr}
    (h : mm.allocGlobal size align ro c u sp r = .ok (p, mm')) :
    heapKinds mm' = heapKinds mm := by
  unfold Mem.allocGlobal at h
  exact hk_alloc (by cases ro <;> rfl) h

theorem hk_allocFunc {c : Nat} {u l : Bool} {p : Ptr} (h : mm.allocFunc c u l = .ok (p, mm')) :
    heapKinds mm' = heapKinds mm :=
  hk_alloc rfl h

theorem hk_initGlobal {b : BlockId} {t : Ty} {v : Val} (h : mm.initGlobal b t v = .ok mm') :
    heapKinds mm' = heapKinds mm := by
  unfold Mem.initGlobal at h
  split at h
  · cases h
  · split at h
    · split at h
      · cases h; rfl
      · cases h
    · cases h

theorem hk_markCopy (mm : Mem) (b : BlockId) : heapKinds (mm.markCopy b) = heapKinds mm :=
  hk_modifyMeta mm b fun _ => rfl

theorem hk_allocCopy {size align c : Nat} {bs : List Byte} {p : Ptr}
    (h : mm.allocCopy size align bs c = .ok (p, mm')) : heapKinds mm' = heapKinds mm := by
  simp only [Mem.allocCopy, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i r hr
    obtain ⟨p₀, m₀⟩ := r
    cases h
    exact (hk_writeBytes _ _ _ _).trans ((hk_markCopy _ _).trans (hk_alloc rfl hr))

theorem hk_poisonFrom (mm : Mem) (b : BlockId) (o : Nat) :
    heapKinds (mm.poisonFrom b o) = heapKinds mm := by
  unfold Mem.poisonFrom; split <;> rfl

theorem hk_poisonRange (mm : Mem) (b : BlockId) (o n : Nat) :
    heapKinds (mm.poisonRange b o n) = heapKinds mm := rfl

theorem hk_foldl_poisonRange (b : BlockId) :
    ∀ (rs : List (Nat × Nat)) (mm : Mem),
      heapKinds (rs.foldl (fun m (o, c) => m.poisonRange b o c) mm) = heapKinds mm
  | [], _ => rfl
  | _ :: rs, mm => by rw [List.foldl_cons, hk_foldl_poisonRange b rs]; rfl

theorem hk_poisonArg (mm : Mem) (n : Option Nat) (v : Val) :
    heapKinds (mm.poisonArg n v) = heapKinds mm := by
  unfold Mem.poisonArg
  split
  · split
    · split
      · rfl
      · split
        · exact hk_poisonFrom _ _ _
        · exact hk_foldl_poisonRange _ _ _
    · rfl
  · rfl

theorem hk_freeCopy (mm : Mem) (v : Val) : heapKinds (mm.freeCopy v) = heapKinds mm := by
  unfold Mem.freeCopy; split
  · exact hk_endAll _ _
  · rfl

theorem hk_foldl_writeBytes {γ : Type} (f : γ → BlockId × Nat × List Byte) :
    ∀ (xs : List γ) (mm : Mem),
      heapKinds (xs.foldl (fun m x => m.writeBytes (f x).1 (f x).2.1 (f x).2.2) mm) = heapKinds mm
  | [], _ => rfl
  | _ :: xs, mm => by rw [List.foldl_cons, hk_foldl_writeBytes f xs]; rfl

/-- A fold of steps that each keep the heap kinds. -/
theorem hk_foldl {γ : Type} {g : Mem → γ → Mem} (hg : ∀ mm x, heapKinds (g mm x) = heapKinds mm) :
    ∀ (xs : List γ) (mm : Mem), heapKinds (xs.foldl g mm) = heapKinds mm
  | [], _ => rfl
  | x :: xs, mm => by rw [List.foldl_cons, hk_foldl hg xs, hg]

theorem hk_maskUnread (mm : Mem) (p : PPtr) (ur : List Nat) :
    heapKinds (mm.maskUnread p ur) = heapKinds mm := by
  unfold Mem.maskUnread
  split
  · rfl
  · split
    · exact hk_foldl_writeBytes (fun y => (_, y, [Byte.poison])) _ _
    · rfl

theorem hk_maskCopied (mm : Mem) (d s : PPtr) (ur : List Nat) :
    heapKinds (mm.maskCopied d s ur) = heapKinds mm := by
  unfold Mem.maskCopied
  split
  · exact hk_maskUnread _ _ _
  · rfl

theorem hk_escapeVal (mm : Mem) (v : Val) : heapKinds (mm.escapeVal v) = heapKinds mm := by
  unfold Mem.escapeVal
  generalize v.ptrBlocks = bs
  induction bs generalizing mm with
  | nil => rfl
  | cons b bs ih => rw [List.foldl_cons, ih, hk_escape]

theorem hk_poisonMem (a : ParamAttrs) (u : Bool) (x : Option Val) (mm : Mem) :
    heapKinds (a.poisonMem u x mm) = heapKinds mm := by
  unfold ParamAttrs.poisonMem
  split
  · exact hk_poisonArg _ _ _
  · rfl

theorem hk_finalize (pr : ParamShadow) (mm : Mem) : heapKinds (pr.finalize mm) = heapKinds mm := by
  unfold ParamShadow.finalize
  split
  · split
    · rfl
    · refine hk_foldl (fun mm x => ?_) _ _
      obtain ⟨st, len⟩ := x
      refine hk_foldl (fun mm y => ?_) _ _
      obtain ⟨o, n⟩ := y
      refine hk_foldl (fun mm z => ?_) _ _
      obtain ⟨g, c⟩ := z
      rfl
  · rfl

end Mem

/-! ## Steps that keep the tracked part -/

section Walk

variable {α β γ : Type} {w : Who}

/-- An oracle choice moves its counter only. -/
theorem tk_choose (k : ChoiceKind) : Fixes Tracked (choose k : M Nat) :=
  Fixes.choose' fun _ => rfl

theorem run_memWrite (f : Mem → Except Outcome Mem) (o : Orc) (s : St) :
    (memWrite f).run o s = match f s.mem with
      | .ok mm' => .ret [] (.ok (), s.setMem mm')
      | .error e => .ret [] (.error e, s) := by
  unfold memWrite
  rw [SemM.run_bind, show (getMem : M Mem).run o s = .ret [] (.ok s.mem, s) from rfl, T.ret_bind,
    T.prepend_nil]
  dsimp only
  cases h : f s.mem with
  | ok mm' =>
    rw [SemM.run_bind, liftExcept_ok, SemM.run_pure, T.ret_bind, T.prepend_nil]
    rfl
  | error e =>
    rw [SemM.run_bind, liftExcept_error, SemM.run_throw, T.ret_bind, T.prepend_nil]
    rfl

theorem run_liftMem (f : Mem → Except Outcome (α × Mem)) (o : Orc) (s : St) :
    (liftMem f).run o s = match f s.mem with
      | .ok (a, mm') => .ret [] (.ok a, s.setMem mm')
      | .error e => .ret [] (.error e, s) := by
  unfold liftMem
  rw [SemM.run_bind, show (getMem : M Mem).run o s = .ret [] (.ok s.mem, s) from rfl, T.ret_bind,
    T.prepend_nil]
  dsimp only
  cases h : f s.mem with
  | ok r =>
    obtain ⟨a, mm'⟩ := r
    rw [SemM.run_bind, liftExcept_ok, SemM.run_pure, T.ret_bind, T.prepend_nil]
    dsimp only
    rw [SemM.run_bind]
    rfl
  | error e =>
    rw [SemM.run_bind, liftExcept_error, SemM.run_throw, T.ret_bind, T.prepend_nil]
    rfl

theorem tracked_setMem {s : St} {mm : Mem} (h : heapKinds mm = heapKinds s.mem) :
    Tracked (s.setMem mm) = Tracked s := by
  simp only [Tracked, St.mem_setMem, St.atexit_setMem, h]

/-- **A memory write that keeps the heap kinds**, whenever it succeeds. -/
theorem tk_memWrite {f : Mem → Except Outcome Mem}
    (hf : ∀ mm mm', f mm = .ok mm' → heapKinds mm' = heapKinds mm) : Fixes Tracked (memWrite f) := by
  refine Fixes.of_run fun o s l r s' h => ?_
  rw [run_memWrite] at h
  cases hfm : f s.mem with
  | error e => rw [hfm] at h; cases h; rfl
  | ok mm' => rw [hfm] at h; cases h; exact tracked_setMem (hf _ _ hfm)

/-- **A memory operation with a result that keeps the heap kinds**, whenever it succeeds. -/
theorem tk_liftMem {f : Mem → Except Outcome (α × Mem)}
    (hf : ∀ mm a mm', f mm = .ok (a, mm') → heapKinds mm' = heapKinds mm) :
    Fixes Tracked (liftMem f) := by
  refine Fixes.of_run fun o s l r s' h => ?_
  rw [run_liftMem] at h
  cases hfm : f s.mem with
  | error e => rw [hfm] at h; cases h; rfl
  | ok r =>
    obtain ⟨a, mm'⟩ := r
    rw [hfm] at h; cases h; exact tracked_setMem (hf _ _ _ hfm)

/-- `ptrtoint`'s exposure marks a block escaped and notes what the environment holds. -/
theorem tracked_expose (s : St) (q : Ptr) : Tracked (s.expose q) = Tracked s := by
  simp only [Tracked, St.mem_expose, Mem.hk_escape]
  rfl

/-- One step of a `tk_keeps` walk: a leaf with its `Fixes` lemma. Extended by `macro_rules`. -/
syntax "tk_leaf" : tactic

macro_rules | `(tactic| tk_leaf) => `(tactic| exact Fixes.pure' _)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact Fixes.throw' _)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact Fixes.throwThe' _)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact Fixes.get')
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_choose _)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact Fixes.emit' _)

/-- A memory write of the walk keeps the heap kinds (`tk_memWrite`'s side goal). -/
theorem hk_write_of {f : Mem → Except Outcome Mem} (g : Mem → Mem) (hfg : ∀ mm, f mm = .ok (g mm))
    (hg : ∀ mm, heapKinds (g mm) = heapKinds mm) :
    ∀ mm mm', f mm = .ok mm' → heapKinds mm' = heapKinds mm := by
  intro mm mm' h
  rw [hfg] at h
  cases h
  exact hg mm

/-- The memory writes of the walk, each with the lemma that it keeps the heap kinds. -/
syntax "tk_hk_write" : tactic

macro_rules
  | `(tactic| tk_hk_write) => `(tactic| first
    | exact fun _ _ h => Mem.hk_store h | exact fun _ _ h => Mem.hk_storeVia h
    | exact fun _ _ h => Mem.hk_charge h
    | exact fun _ _ h => Mem.hk_popFrame h
    | exact fun _ _ h => Mem.hk_pushFrameB h | exact fun _ _ h => Mem.hk_lifetime h
    | exact fun _ _ h => Mem.hk_memcpy h | exact fun _ _ h => Mem.hk_memmove h
    | exact fun _ _ h => Mem.hk_memset h | exact fun _ _ h => Mem.hk_stackrestore h
    | exact fun _ _ h => Mem.hk_initGlobal h | exact fun _ _ h => Mem.hk_free h
    | (refine hk_write_of _ (fun _ => rfl) fun _ => ?_; first
      | exact Mem.hk_setHidden _ _ _ | exact Mem.hk_setFrameHidden _ _
      | exact Mem.hk_maskUnread _ _ _ | exact Mem.hk_maskCopied _ _ _ _
      | exact Mem.hk_poisonArg _ _ _ | exact Mem.hk_freeCopy _ _
      | exact Mem.hk_writeBytes _ _ _ _ | exact Mem.hk_escapeVal _ _
      | exact Mem.hk_foldl (fun _ _ => by split <;> rfl) _ _
      | exact Mem.hk_poisonMem _ _ _ _ | exact Mem.hk_finalize _ _
      | rfl))

/-- The allocations of the walk, each with the lemma that it keeps the heap kinds. -/
syntax "tk_hk_alloc" : tactic

macro_rules
  | `(tactic| tk_hk_alloc) => `(tactic| first
    | exact fun _ _ _ h => Mem.hk_alloca h | exact fun _ _ _ h => Mem.hk_allocaB h
    | exact fun _ _ _ h => Mem.hk_stacksave h
    | exact fun _ _ _ h => Mem.hk_allocCopy h | exact fun _ _ _ h => Mem.hk_allocGlobal h
    | exact fun _ _ _ h => Mem.hk_allocFunc h)

/-- A memory operation of the walk. -/
syntax "tk_mem" : tactic

macro_rules
  | `(tactic| tk_mem) => `(tactic| first
    | (with_reducible refine tk_memWrite ?_); tk_hk_write
    | (with_reducible refine tk_liftMem ?_); tk_hk_alloc)

/-- Prove `Fixes Tracked x` by decomposing `x` down to leaves (`tk_leaf`), memory operations
(`tk_mem`), state updates (`modify f`, with the side goal that `f` keeps the tracked part, closed by
`rfl` on the setters of the other fields) and hypotheses. Goals it cannot decompose are left open. -/
macro "tk_keeps" : tactic => `(tactic| repeat' (first
  | with_reducible tk_leaf
  | tk_mem
  | assumption
  | with_reducible refine Fixes.bind ?_ fun _ => ?_
  | with_reducible refine Fixes.map ?_
  | with_reducible refine Fixes.discard ?_
  | with_reducible refine Fixes.mapM_list (fun _ => ?_)
  | with_reducible refine Fixes.forIn_list (fun _ _ => ?_)
  | with_reducible refine Fixes.forIn_array (fun _ _ => ?_) _ _
  | with_reducible refine Fixes.modify' ?_
  | (intro _; rfl)
  | exact fun s => tracked_expose s _
  | split
  | dsimp only))

theorem tk_liftExcept (e : Except Outcome α) : Fixes Tracked (IR.liftExcept e) := by
  cases e <;> simp only [liftExcept_ok, liftExcept_error] <;> tk_keeps
theorem tk_ub (why : String) : Fixes Tracked (ub why : M α) := Fixes.throw' _
theorem tk_unsupported (w : String) : Fixes Tracked (unsupported w : M α) := Fixes.throw' _
theorem tk_throwIllFormed (w : String) : Fixes Tracked (throwIllFormed w : M α) :=
  Fixes.throwThe' _
theorem tk_getMem : Fixes Tracked getMem := by unfold getMem; tk_keeps
theorem tk_getAddrs : Fixes Tracked getAddrs := by unfold getAddrs; tk_keeps

macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_liftExcept _)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_ub _)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_unsupported _)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_throwIllFormed _)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_getMem)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_getAddrs)

/-- A memory read changes nothing. -/
theorem tk_memRead (f : Mem → Except Outcome α) : Fixes Tracked (memRead f) := by
  unfold memRead; tk_keeps

macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_memRead _)

/-- An operation on the thread's stack keeps the blocks (`Heap.toMem` of the unchanged heap). -/
theorem tk_stackWrite (f : Stack → Except Outcome Stack) :
    Fixes Tracked (stackWrite f : M Unit) := by
  rw [stackWrite_mem]
  exact tk_memWrite fun mm mm' h => by
    cases hf : f mm.stack with
    | error e => rw [hf] at h; cases h
    | ok k => rw [hf] at h; cases h; rfl

macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_stackWrite _)

/-- A request that creates no heap block: every request but `malloc`, `calloc` and `realloc`,
which only `Libc.exec` and the C++ runtime (`Eh`) make, in an environment frame
(`SvComp/EnvKeeps.lean`). -/
def _root_.LLVM2Lean.IR.CReq.noHeap {β : Type} : CReq β → Bool
  | .malloc .. | .calloc .. | .realloc .. => false
  | _ => true

theorem hk_setRegion (mm : Mem) (b : BlockId) (r : Region) :
    heapKinds (mm.setRegion b r) = heapKinds mm :=
  Mem.hk_modifyMeta mm b fun _ => rfl

/-- **A request that creates no heap block keeps the tracked part** (`memAccess` at `Mem`). -/
theorem tk_access {β : Type} (r : CReq β) (hr : r.noHeap = true) :
    Fixes Tracked (LHeap.access (H := Mem) w r) := by
  rw [access_mem]
  cases r with
  | malloc => cases hr
  | calloc => cases hr
  | realloc => cases hr
  | load => exact tk_memRead _
  | readCStr => exact tk_memRead _
  | byvalBytes => exact tk_memRead _
  | fixedOf => exact tk_memRead _
  | liveOf => exact tk_memRead _
  | actMark => exact tk_memRead _
  | since => exact tk_memRead _
  | liveHeap => exact tk_memRead _
  | fence => exact Fixes.pure' _
  | actExit => exact Fixes.pure' _
  | rmw => exact tk_liftMem fun _ _ _ h => Mem.hk_rmw h
  | copy =>
    simp only [memAccess]
    split
    · exact tk_memWrite fun _ _ h => Mem.hk_memmove h
    · exact tk_memWrite fun _ _ h => Mem.hk_memcpy h
  | allocCopy => exact tk_liftMem fun _ _ _ h => Mem.hk_allocCopy h
  | alloca => exact tk_liftMem fun _ _ _ h => Mem.hk_alloca h
  | allocGlobal => exact tk_liftMem fun _ _ _ h => Mem.hk_allocGlobal h
  | allocFunc => exact tk_liftMem fun _ _ _ h => Mem.hk_allocFunc h
  | stacksave => exact tk_liftMem fun _ _ _ h => Mem.hk_stacksave h
  | store => exact tk_memWrite fun _ _ h => Mem.hk_storeVia h
  | memset => exact tk_memWrite fun _ _ h => Mem.hk_memset h
  | lifetime => exact tk_memWrite fun _ _ h => Mem.hk_lifetime h
  | initGlobal => exact tk_memWrite fun _ _ h => Mem.hk_initGlobal h
  | free => exact tk_memWrite fun _ _ h => Mem.hk_free h
  | freeStack => exact tk_memWrite fun _ _ h => by cases h; exact Mem.hk_freeAll _ _
  | pushFrame => exact tk_memWrite fun _ _ h => Mem.hk_pushFrameB h
  | popFrame => exact tk_memWrite fun _ _ h => Mem.hk_popFrame h
  | stackrestore => exact tk_memWrite fun _ _ h => Mem.hk_stackrestore h
  | maskCopied =>
    exact tk_memWrite (hk_write_of _ (fun _ => rfl) fun _ => Mem.hk_maskCopied _ _ _ _)
  | storeBack =>
    exact tk_memWrite (hk_write_of _ (fun _ => rfl) fun _ => Mem.hk_maskUnread _ _ _)
  | poisonAt =>
    exact tk_memWrite (hk_write_of _ (fun _ => rfl)
      fun _ => Mem.hk_foldl (fun _ _ => by split <;> rfl) _ _)
  | poisonRun b o n =>
    exact tk_memWrite (hk_write_of (fun mm => mm.writeBytes b o (Byte.poisons n)) (fun _ => rfl)
      fun _ => Mem.hk_writeBytes _ _ _ _)
  | finalize => exact tk_memWrite (hk_write_of _ (fun _ => rfl) fun _ => Mem.hk_finalize _ _)
  | poisonArg =>
    exact tk_memWrite (hk_write_of _ (fun _ => rfl) fun _ => Mem.hk_poisonArg _ _ _)
  | poisonParam =>
    exact tk_memWrite (hk_write_of _ (fun _ => rfl) fun _ => Mem.hk_poisonMem _ _ _ _)
  | freeCopy => exact tk_memWrite (hk_write_of _ (fun _ => rfl) fun _ => Mem.hk_freeCopy _ _)
  | setHidden => exact tk_memWrite (hk_write_of _ (fun _ => rfl) fun _ => Mem.hk_setHidden _ _ _)
  | setFrameHidden =>
    exact tk_memWrite (hk_write_of _ (fun _ => rfl) fun _ => Mem.hk_setFrameHidden _ _)
  | setNoModRef =>
    exact tk_memWrite (hk_write_of _ (fun _ => rfl) fun _ => Mem.hk_setNoModRef _ _ _)
  | setRegion => exact tk_memWrite (hk_write_of _ (fun _ => rfl) fun _ => hk_setRegion _ _ _)
  | expose => exact tk_memWrite (hk_write_of _ (fun _ => rfl) fun _ => Mem.hk_escape _ _)

macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_access _ rfl)

/-! ### Activation limits (`Sem/State.lean`) -/

theorem tk_checkEffect (p : PPtr) (n : Nat) (w d : Bool) :
    Fixes Tracked (checkEffect p n w d) := by
  unfold checkEffect; simp only [checkForeign_mem, pure_bind]; tk_keeps
theorem tk_checkFree (b : BlockId) (via : Option Ptr) (fam : Option Fam) :
    Fixes Tracked (checkFree b via fam) := by
  unfold checkFree; simp only [HeapReg.freeNote_mem]; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_checkEffect _ _ _ _)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_checkFree _ _ _)
theorem tk_checkRead (p : PPtr) (n : Nat) : Fixes Tracked (checkRead p n) := by
  unfold checkRead; tk_keeps
theorem tk_poisonInits (z : Option InitPz) : Fixes Tracked (poisonInits z) := by
  unfold poisonInits; tk_keeps
theorem tk_checkWrite (p : PPtr) (n : Nat) : Fixes Tracked (checkWrite p n) := by
  unfold checkWrite; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_checkRead _ _)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_poisonInits _)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_checkWrite _ _)
theorem tk_checkRmw (p : PPtr) (n : Nat) : Fixes Tracked (checkRmw p n) := by
  unfold checkRmw; tk_keeps
theorem tk_checkAtomicWrite (p : PPtr) (n : Nat) : Fixes Tracked (checkAtomicWrite p n) := by
  unfold checkAtomicWrite; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_checkRmw _ _)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_checkAtomicWrite _ _)
theorem tk_checkAtomicRmw (p : PPtr) (n : Nat) : Fixes Tracked (checkAtomicRmw p n) := by
  unfold checkAtomicRmw; tk_keeps
/-- The `nofree` check after a call that may free (`fnNofreeAfter`): a refusal or the value. -/
theorem tk_fnNofreeAfter {α : Type} (why : Option String) (v : α) :
    Fixes Tracked (fnNofreeAfter why v) := by
  unfold fnNofreeAfter; split <;> tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_checkAtomicRmw _ _)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_fnNofreeAfter _ _)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_callbacksForbidden)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_effectBound)

/-! ### Values (the monad-generic helpers of `IR/Value`, at `M`) -/

theorem tk_asInt (w : Nat) (v : Val) : Fixes Tracked (v.asInt w : M (PVal w)) := by
  unfold Val.asInt; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_asInt _ _)
theorem tk_asIntLanes (w : Nat) (v : Val) :
    Fixes Tracked (v.asIntLanes w : M (List (PVal w))) := by
  unfold Val.asIntLanes; tk_keeps
theorem tk_asPtr (v : Val) : Fixes Tracked (v.asPtr : M PPtr) := by unfold Val.asPtr; tk_keeps
theorem tk_asVec (v : Val) : Fixes Tracked (v.asVec : M (List Val)) := by
  unfold Val.asVec; tk_keeps
theorem tk_asAgg (v : Val) : Fixes Tracked (v.asAgg : M (List Val)) := by
  unfold Val.asAgg; tk_keeps
theorem tk_asBytes (v : Val) : Fixes Tracked (v.asBytes : M (List Byte)) := by
  unfold Val.asBytes; tk_keeps
theorem tk_getDefined {w : Nat} (why : String) (x : PVal w) :
    Fixes Tracked (PVal.getDefined why x : M (BitVec w)) := by
  unfold PVal.getDefined; tk_keeps

macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_asIntLanes _ _)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_asPtr _)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_asVec _)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_asAgg _)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_asBytes _)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_getDefined _ _)

theorem tk_asCond (w : Nat) (why : String) (v : Val) :
    Fixes Tracked (v.asCond w why : M (BitVec w)) := by
  unfold Val.asCond; tk_keeps
theorem tk_ibinRun {w : Nat} (op : IBinOp) (fl : IFlags) (a b : PVal w) :
    Fixes Tracked (op.run fl a b : M (PVal w)) := by
  unfold IBinOp.run; tk_keeps
theorem tk_runLanes {w : Nat} (op : IBinOp) (fl : IFlags) (a b : List (PVal w)) :
    Fixes Tracked (op.runLanes fl a b : M (List (PVal w))) := by
  unfold IBinOp.runLanes; tk_keeps

macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_asCond _ _ _)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_ibinRun _ _ _ _)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_runLanes _ _ _ _)

theorem tk_binOp (op : IBinOp) (fl : IFlags) (w : Nat) (a b : Val) :
    Fixes Tracked (Val.binOp op fl w a b : M Val) := by
  unfold Val.binOp; tk_keeps
theorem tk_icmp (p : ICmpPred) (s : Bool) (w : Nat) (a b : Val) :
    Fixes Tracked (Val.icmp p s w a b : M Val) := by
  unfold Val.icmp; tk_keeps
theorem tk_cast (op : CastOp) (fl : CastFlags) (w v : Nat) (a : Val) :
    Fixes Tracked (Val.cast op fl w v a : M Val) := by
  unfold Val.cast; tk_keeps
theorem tk_select1 (t : Ty) (c a b : Val) : Fixes Tracked (Val.select1 t c a b : M Val) := by
  unfold Val.select1; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_select1 _ _ _ _)
theorem tk_select (t : Ty) (c a b : Val) : Fixes Tracked (Val.select t c a b : M Val) := by
  unfold Val.select; tk_keeps
theorem tk_extractElement (vt : Ty) (w : Nat) (v i : Val) :
    Fixes Tracked (Val.extractElement vt w v i : M Val) := by
  unfold Val.extractElement; tk_keeps
theorem tk_insertElement (vt : Ty) (w : Nat) (v e i : Val) :
    Fixes Tracked (Val.insertElement vt w v e i : M Val) := by
  unfold Val.insertElement; tk_keeps
theorem tk_shuffle (t : Ty) (a b : Val) (mask : List (Option Nat)) :
    Fixes Tracked (Val.shuffle t a b mask : M Val) := by
  unfold Val.shuffle; tk_keeps
theorem tk_extractValue : ∀ (v : Val) (is : List Nat),
    Fixes Tracked (Val.extractValue v is : M Val)
  | v, [] => by unfold Val.extractValue; tk_keeps
  | v, i :: is => by unfold Val.extractValue; tk_keeps; exact tk_extractValue _ is
theorem tk_insertValue : ∀ (v e : Val) (is : List Nat),
    Fixes Tracked (Val.insertValue v e is : M Val)
  | v, e, [] => by unfold Val.insertValue; tk_keeps
  | v, e, i :: is => by unfold Val.insertValue; tk_keeps; exact tk_insertValue _ e is

macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_binOp _ _ _ _ _)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_icmp _ _ _ _ _)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_cast _ _ _ _ _)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_select _ _ _ _)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_extractElement _ _ _ _)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_insertElement _ _ _ _ _)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_shuffle _ _ _ _)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_extractValue _ _)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_insertValue _ _ _)

/-! ### Conversions, `getelementptr`, constants and operands -/

theorem tk_bitLanes (w : Nat) (v : Val) : Fixes Tracked (v.bitLanes w) := by
  unfold Val.bitLanes; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_bitLanes _ _)
theorem tk_byteResolveR (b : Byte) : Fixes Tracked (b.resolveR) := by
  unfold Byte.resolveR; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_byteResolveR _)
theorem tk_bytesResolveR (bs : List Byte) : Fixes Tracked (Bytes.resolveR bs) := by
  unfold Bytes.resolveR; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_bytesResolveR _)
theorem tk_bytesCastR (t : Ty) (bs : List Byte) : Fixes Tracked (Bytes.castR t bs) := by
  unfold Bytes.castR; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_bytesCastR _ _)
theorem tk_bitcastLanesVal (src dst : Ty) (v : Val) :
    Fixes Tracked (bitcastLanesVal src dst v) := by
  unfold bitcastLanesVal; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_bitcastLanesVal _ _ _)
theorem tk_bitcastVal (src dst : Ty) (v : Val) : Fixes Tracked (bitcastVal src dst v) := by
  unfold bitcastVal; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_bitcastVal _ _ _)
theorem tk_fixedR (p : PPtr) : Fixes Tracked (p.fixedR) := by
  unfold PPtr.fixedR; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_fixedR _)
theorem tk_checkR (p : Ptr) (n a : Nat) (acc : Mem.Access) :
    Fixes Tracked (checkR p n a acc) := by
  unfold checkR; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_checkR _ _ _ _)
theorem tk_exposeR (q : Ptr) : Fixes Tracked (exposeR q : M Unit) := by
  rw [exposeR_mem]; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_exposeR _)
theorem tk_addrR (p : PPtr) : Fixes Tracked (p.addrR) := by
  unfold PPtr.addrR; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_addrR _)
theorem tk_castR (d : AddrSpace) (p : PPtr) : Fixes Tracked (p.castR d) := by
  unfold PPtr.castR; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_castR _ _)
theorem tk_toIntR (b : Nat) (p : PPtr) : Fixes Tracked (p.toIntR b) := by
  unfold PPtr.toIntR; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_toIntR _ _)
theorem tk_stampR (p : PPtr) : Fixes Tracked (p.stampR) := by
  unfold PPtr.stampR; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_stampR _)
theorem tk_castVal (op : CastOp) (fl : CastFlags) (src dst : Ty) (v : Val) :
    Fixes Tracked (castVal op fl src dst v) := by
  unfold castVal; tk_keeps
theorem tk_asIdx (v : Val) : Fixes Tracked v.asIdx := by unfold Val.asIdx; tk_keeps
theorem tk_addrOf (w : String) (p : Option Ptr) : Fixes Tracked (addrOf w p) := by
  unfold addrOf; tk_keeps

macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_castVal _ _ _ _ _)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_asIdx _)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_addrOf _ _)

/-- By induction on the indices: `gepWalk` recurses on their tail. -/
theorem tk_gepWalk (t : Ty) (is : List Int) : Fixes Tracked (gepWalk t is) := by
  induction is generalizing t with
  | nil => cases t <;> simp only [gepWalk] <;> tk_keeps
  | cons i is ih => cases t <;> simp only [gepWalk] <;> tk_keeps <;> exact ih _
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_gepWalk _ _)
theorem tk_gepTerms (t : Ty) (is : List Int) : Fixes Tracked (gepTerms t is) := by
  unfold gepTerms; tk_keeps
theorem tk_blockSize (b : BlockId) : Fixes Tracked (blockSize? b) := by
  unfold blockSize?; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_gepTerms _ _)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_blockSize _)
/-- The base address of a block (`nusw`/`nuw` wrap checks off an object): a record read. -/
theorem tk_blockAddr (b : BlockId) : Fixes Tracked (blockAddr? b) := by
  unfold blockAddr?; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_blockAddr _)
theorem tk_gep (fl : GepFlags) (t : Ty) (base : PPtr) (idxs : List ((w : Nat) × PVal w))
    (as : AddrSpace) : Fixes Tracked (gep fl t base idxs as) := by
  unfold gep; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_gep _ _ _ _ _)

/-- A pointer without provenance resolved to its one contributing block (`provRes`): the
addresses and record reads, no write. -/
theorem tk_provRes (ρ : Env) (sl : I2PSlice) (v : Val) : Fixes Tracked (provRes ρ sl v) := by
  unfold provRes; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_provRes _ _ _)

/-! Constants are evaluated by structural recursion (nested in lists): mutual induction. The
recursive calls are used through `exact`/term mode (a `have` of a recursive call inside the tactic
block made elaboration time out). -/

mutual
theorem tk_constEval : ∀ c : Const, Fixes Tracked c.eval
  | .int .. | .poison _ | .undef _ | .null _ | .zero _ => by rw [Const.eval]; tk_keeps
  | .global _ _ | .func _ | .extern _ | .blockaddr .. => by rw [Const.eval]; tk_keeps
  | .vec _ cs => by rw [Const.eval]; tk_keeps; exact tk_constEvalList cs
  | .arr _ cs => by rw [Const.eval]; tk_keeps; exact tk_constEvalList cs
  | .struct _ cs => by rw [Const.eval]; tk_keeps; exact tk_constEvalList cs
  | .bin _ _ _ a b => by
    rw [Const.eval]
    exact Fixes.bind (tk_constEval a) fun _ =>
      Fixes.bind (tk_constEval b) fun _ => tk_binOp _ _ _ _ _
  | .cast _ _ _ _ c => by
    rw [Const.eval]
    exact Fixes.bind (tk_constEval c) fun _ =>
      Fixes.bind (tk_castVal _ _ _ _ _) fun _ => tk_provRes _ _ _
  | .gep _ _ base idxs => by
    rw [Const.eval]; tk_keeps
    all_goals first | exact tk_constEval base | exact tk_constEvalList idxs
theorem tk_constEvalList : ∀ cs : List Const, Fixes Tracked (Const.evalList cs)
  | [] => by rw [Const.evalList]; tk_keeps
  | c :: cs => by
    rw [Const.evalList]
    exact Fixes.bind (tk_constEval c) fun _ =>
      Fixes.bind (tk_constEvalList cs) fun _ => Fixes.pure' _
end

theorem tk_opdEval (ρ : Env) (a : Opd) : Fixes Tracked (a.eval ρ) := by
  cases a with
  | loc l => simp only [Opd.eval]; tk_keeps
  | const c => exact tk_constEval c
theorem tk_opdEvalList (ρ : Env) (as : List Opd) : Fixes Tracked (Opd.evalList ρ as) :=
  Fixes.mapM_list (fun _ => tk_opdEval ρ _)

macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_opdEval _ _)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_opdEvalList _ _)

/-- A pointer at its use, resolved to its contributor's block (`PPtr.resolveR`): a state read. -/
theorem tk_resolveR (p : PPtr) (n al : Nat) (c : Bool) : Fixes Tracked (p.resolveR n al c) := by
  unfold PPtr.resolveR; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_resolveR _ _ _ _)
theorem tk_resolveP (p : PPtr) (n : Nat) (c : Bool) : Fixes Tracked (p.resolveP n c) := by
  unfold PPtr.resolveP; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_resolveP _ _ _)

/-! ### Instructions -/

theorem tk_ptrIcmp (p : ICmpPred) (s : Bool) (a b : PPtr) :
    Fixes Tracked (ptrIcmp p s a b) := by
  unfold ptrIcmp; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_ptrIcmp _ _ _ _)
theorem tk_icmpVal (p : ICmpPred) (s : Bool) (t : Ty) (a b : Val) :
    Fixes Tracked (icmpVal p s t a b) := by
  unfold icmpVal; tk_keeps
/-- One internal choice per leaf: recursion on the count. -/
theorem tk_chooseInts : ∀ n, Fixes Tracked (chooseInts n)
  | 0 => by rw [chooseInts]; tk_keeps
  | n + 1 => by
    rw [chooseInts]
    exact Fixes.bind (tk_choose _) fun _ =>
      Fixes.bind (tk_chooseInts n) fun _ => Fixes.pure' _
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_chooseInts _)
theorem tk_freezeVal (v : Val) : Fixes Tracked (freezeVal v) := by
  unfold freezeVal; tk_keeps
theorem tk_applyLeaf (md : ValMd) (v : Val) : Fixes Tracked (md.applyLeaf v) := by
  unfold ValMd.applyLeaf; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_applyLeaf _ _)
theorem tk_mdApply (md : ValMd) (v : Val) : Fixes Tracked (md.apply v) := by
  unfold ValMd.apply; tk_keeps

macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_icmpVal _ _ _ _ _)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_freezeVal _)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_mdApply _ _)
theorem tk_mdApplyPoison (md : ValMd) (v : Val) : Fixes Tracked (md.applyPoison v) := by
  unfold ValMd.applyPoison; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_mdApplyPoison _ _)

/-! ### Floating point (`Sem/Float.lean`) -/

theorem tk_decode {α : Type} (k : ChoiceKind) (dec : Nat → α) :
    Fixes Tracked (FVM.decode k dec : M α) :=
  Fixes.of_run fun _ _ _ _ _ h => by cases h; rfl
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_decode _ _)
theorem tk_pick {w : Nat} (fp : FpCfg) (cs : List (BitVec w)) : Fixes Tracked (pick fp cs) := by
  unfold pick; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_pick _ _)
theorem tk_fbinVal (fp : FpCfg) (op : FBinOp) (fl : FFlags) (f : FTy) (a b : Val) :
    Fixes Tracked (fbinVal fp op fl f a b) := by unfold fbinVal; tk_keeps
theorem tk_fnegVal (fp : FpCfg) (fl : FFlags) (f : FTy) (a : Val) :
    Fixes Tracked (fnegVal fp fl f a) := by unfold fnegVal; tk_keeps
theorem tk_fcmpVal (p : FCmpPred) (fl : FFlags) (f : FTy) (a b : Val) :
    Fixes Tracked (fcmpVal p fl f a b) := by unfold fcmpVal; tk_keeps
theorem tk_fcastVal (fp : FpCfg) (op : FCastOp) (fl : FFlags) (nn : Bool) (src dst : Ty)
    (v : Val) : Fixes Tracked (fcastVal fp op fl nn src dst v) := by unfold fcastVal; tk_keeps
theorem tk_fmaVal (fp : FpCfg) (t : Ty) (a b c : Val) : Fixes Tracked (fmaVal fp t a b c) := by
  unfold fmaVal; tk_keeps
theorem tk_fmuladdVal (fp : FpCfg) (t : Ty) (a b c : Val) :
    Fixes Tracked (fmuladdVal fp t a b c) := by unfold fmuladdVal FVM.either; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_fbinVal _ _ _ _ _ _)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_fnegVal _ _ _ _)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_fcmpVal _ _ _ _ _)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_fcastVal _ _ _ _ _ _ _)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_fmaVal _ _ _ _ _)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_fmuladdVal _ _ _ _ _)
/-- A contraction's guard and operands: operand reads and `unsupported`. -/
theorem tk_holds (ρ : Env) (c : Contraction) : Fixes Tracked (c.holds ρ) := by
  unfold Contraction.holds; tk_keeps
theorem tk_fmaRead (nd : NanDefault) (f : FTy) (ρ : Env) (o : FmaOpd) :
    Fixes Tracked (o.read nd f ρ) := by
  unfold FmaOpd.read; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_holds _ _)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_fmaRead _ _ _ _)
theorem tk_cands (nd : NanDefault) (f : FTy) (ρ : Env) (own : List (BitVec f.width))
    (c : Contraction) : Fixes Tracked (c.cands nd f ρ own) := by
  unfold Contraction.cands; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_cands _ _ _ _ _)
/-- A contracted step (`fbinCVal`): operand reads, choices, `unsupported`. -/
theorem tk_fbinCVal (fp : FpCfg) (op : FBinOp) (fl : FFlags) (f : FTy) (cs : List Contraction)
    (ρ : Env) (a b : Val) : Fixes Tracked (fbinCVal fp op fl f cs ρ a b) := by
  cases cs with
  | nil => exact tk_fbinVal _ _ _ _ _ _
  | cons c cs =>
    simp only [fbinCVal, pickAlt, FVM.either]
    tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_fbinCVal _ _ _ _ _ _ _ _)

theorem tk_syncCheck (a : Atomic) : Fixes Tracked (syncCheck a) := by
  unfold syncCheck; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_syncCheck _)
/-- The `nosync` check at the end of a step: a note, a cut or a refusal. -/
theorem tk_nosyncLate (m : Module) (i : Inst) : Fixes Tracked (nosyncLate m i) := by
  unfold nosyncLate; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_nosyncLate _ _)

theorem tk_bitextractVal (t : Ty) (src off : Val) :
    Fixes Tracked (bitextractVal t src off) := by
  unfold bitextractVal; tk_keeps
theorem tk_bitinsertVal (bt t : Ty) (base v off : Val) :
    Fixes Tracked (bitinsertVal bt t base v off) := by
  unfold bitinsertVal; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_bitextractVal _ _ _)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_bitinsertVal _ _ _ _ _)

/-- The checks before a volatile access (`volatilePre`): a `sideeffect` event, UB or a refusal. -/
theorem tk_volatilePre (okTy : Bool) (what : String) (p : PPtr) (n a : Nat) (acc : Mem.Access) :
    Fixes Tracked (volatilePre okTy what p n a acc) := by
  unfold volatilePre; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_volatilePre _ _ _ _ _ _)

/-- The capture check of a pointer `cmpxchg` (`cmpxchgCapture`): reads the state, may refuse. -/
theorem tk_cmpxchgCapture (t : Ty) (c r : Val) : Fixes Tracked (cmpxchgCapture t c r) := by
  unfold cmpxchgCapture; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_cmpxchgCapture _ _ _)

theorem tk_instExec (ρ : Env) (i : Inst) (ur : List Nat) (fp : FpCfg) (sl : I2PSlice)
    (tgt : Target) : Fixes Tracked (i.exec ρ ur fp sl tgt) := by
  unfold Inst.exec; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_instExec _ _ _ _ _ _)

/-! ### C++ exception runtime (`Sem/Eh.lean`) -/

theorem tk_excBlock (what : String) (v : Val) : Fixes Tracked (Eh.excBlock what v) := by
  unfold Eh.excBlock; tk_keeps
theorem tk_getField (p : Ptr) (off : Nat) (t : Ty) : Fixes Tracked (Eh.getField p off t) := by
  unfold Eh.getField; tk_keeps
theorem tk_setField (p : Ptr) (off : Nat) (t : Ty) (v : Val) :
    Fixes Tracked (Eh.setField p off t v) := by
  unfold Eh.setField; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_excBlock _ _)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_getField _ _ _)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_setField _ _ _ _)
theorem tk_getPtrField (what : String) (p : Ptr) (off : Nat) :
    Fixes Tracked (Eh.getPtrField what p off) := by
  unfold Eh.getPtrField; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_getPtrField _ _ _)
theorem tk_thrownType (what : String) (p : Ptr) : Fixes Tracked (Eh.thrownType what p) := by
  unfold Eh.thrownType; tk_keeps
theorem tk_caught : Fixes Tracked Eh.caught := by unfold Eh.caught; tk_keeps
theorem tk_setCaught (e : List Ptr) : Fixes Tracked (Eh.setCaught e) := by
  unfold Eh.setCaught; tk_keeps
theorem tk_release (p : Ptr) : Fixes Tracked (Eh.release p) := by unfold Eh.release; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_thrownType _ _)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_caught)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_setCaught _)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_release _)
theorem tk_typeidFor (tinfo : Val) : Fixes Tracked (Eh.typeidFor tinfo) := by
  unfold Eh.typeidFor; tk_keeps
theorem tk_catches (m : Module) (h t : GlobalId) : Fixes Tracked (Eh.catches m h t) := by
  unfold Eh.catches; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_typeidFor _)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_catches _ _ _)
/-- The search for a matching clause recurses on the clause list: induction. -/
theorem tk_firstCatch (m : Module) (t : GlobalId) :
    ∀ cs : List CatchClause, Fixes Tracked (Eh.firstCatch m t cs)
  | [] => by rw [Eh.firstCatch]; tk_keeps
  | .all :: _ => by rw [Eh.firstCatch]; tk_keeps
  | .typeinfo g :: cs => by
    rw [Eh.firstCatch]
    exact Fixes.bind (tk_catches m g t) fun b => by
      cases b
      · exact tk_firstCatch m t cs
      · exact Fixes.pure' _
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_firstCatch _ _ _)
theorem tk_adjustedFor (m : Module) (p : Ptr) (c : CatchClause) :
    Fixes Tracked (Eh.adjustedFor m p c) := by
  cases c <;> simp only [Eh.adjustedFor] <;> tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_adjustedFor _ _ _)
theorem tk_landing? (m : Module) (lp : LandingPad) (e : Val) :
    Fixes Tracked (Eh.landing? m lp e) := by
  unfold Eh.landing?; tk_keeps
theorem tk_checkResume (e : Val) : Fixes Tracked (Eh.checkResume e) := by
  unfold Eh.checkResume; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_checkResume _)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_landing? _ _ _)

/-! ### Intrinsics -/

theorem tk_assumeAlignExec (aw ow : Nat) (p a off : Val) :
    Fixes Tracked (assumeAlignExec aw ow p a off) := by
  unfold assumeAlignExec; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_assumeAlignExec _ _ _ _ _)

theorem tk_intLanes (t : Ty) (v : Val) : Fixes Tracked (intLanes t v) := by
  unfold intLanes; tk_keeps
theorem tk_ofLanes (w : Nat) (b : Bool) (xs : List (PVal w)) :
    Fixes Tracked (ofLanes w b xs) := by
  unfold ofLanes; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_intLanes _ _)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_ofLanes _ _ _)
theorem tk_lanes1 (t : Ty) (f : {w : Nat} → PVal w → PVal w) (a : Val) :
    Fixes Tracked (lanes1 t f a) := by
  unfold lanes1; tk_keeps
theorem tk_lanes2 (t : Ty) (f : {w : Nat} → PVal w → PVal w → PVal w) (a b : Val) :
    Fixes Tracked (lanes2 t f a b) := by
  unfold lanes2; tk_keeps
theorem tk_lanes3 (t : Ty) (f : {w : Nat} → PVal w → PVal w → PVal w → PVal w) (a b c : Val) :
    Fixes Tracked (lanes3 t f a b c) := by
  unfold lanes3; tk_keeps
theorem tk_immBool (v : Val) : Fixes Tracked (immBool v) := by unfold immBool; tk_keeps
theorem tk_memLen (w : Nat) (v : Val) : Fixes Tracked (memLen w v) := by unfold memLen; tk_keeps

macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_lanes1 _ _ _)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_lanes2 _ _ _ _)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_lanes3 _ _ _ _ _)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_immBool _)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_memLen _ _)
theorem tk_checkInlineRanges (i : Intrinsic) (d s : PPtr) (n : Nat) :
    Fixes Tracked (checkInlineRanges i d s n) := by unfold checkInlineRanges; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_checkInlineRanges _ _ _ _)

theorem tk_checkStackFree (bs : Stack → List BlockId) (note : Bool) :
    Fixes Tracked (checkStackFree bs note) := by rw [checkStackFree_mem bs note]; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_checkStackFree _ _)

theorem tk_copyOverlapUB (d s : PPtr) (n : Nat) : Fixes Tracked (copyOverlapUB d s n) := by
  unfold copyOverlapUB; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_copyOverlapUB _ _ _)
/-- A volatile `llvm.memcpy`/`memmove`/`memset`'s checks (`volatileBulk`): it reads the state and
emits a `sideeffect` event, or ends in UB or a refusal. -/
theorem tk_volatileBulk (vol : Bool) (i : Intrinsic) (d : PPtr) (s : Option PPtr) (n : Nat) :
    Fixes Tracked (volatileBulk vol i d s n) := by
  unfold volatileBulk; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_volatileBulk _ _ _ _ _)
/-- A volatile memory intrinsic's end (`volatileAfter`): an environment answer and maybe a trap. -/
theorem tk_volatileAfter (vol : Bool) : Fixes Tracked (volatileAfter vol) := by
  unfold volatileAfter; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_volatileAfter _)

/-! The variable argument intrinsics (`Sem/VaList.lean`): the first `va_start` allocates its
save and overflow areas on the stack (`vaBuild`, `CReq.alloca`), `va_end` writes unspecified bytes
into the tag, `va_copy` copies it. -/

theorem tk_vaBuild (pr : VaPrep) : Fixes Tracked (vaBuild pr : M VaRec) := by
  unfold vaBuild; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_vaBuild _)
theorem tk_vaAreas : Fixes Tracked (vaAreas : M (VaRec × Option VaPrep)) := by
  unfold vaAreas; tk_keeps
theorem tk_vaFill (p : Ptr) (bs : List Byte) : Fixes Tracked (vaFill p bs : M Unit) := by
  unfold vaFill; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_vaAreas)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_vaFill _ _)
theorem tk_vaStartExec (p : Val) : Fixes Tracked (vaStartExec p : M Unit) := by
  unfold vaStartExec; tk_keeps
theorem tk_vaEndExec (p : Val) : Fixes Tracked (vaEndExec p : M Unit) := by
  unfold vaEndExec; tk_keeps
theorem tk_vaCopyBytes (d s : PPtr) : Fixes Tracked (vaCopyBytes d s : M Val) := by
  unfold vaCopyBytes; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_vaCopyBytes _ _)
theorem tk_vaCopyExec (d s : Val) : Fixes Tracked (vaCopyExec d s : M Unit) := by
  unfold vaCopyExec; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_vaStartExec _)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_vaEndExec _)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_vaCopyExec _ _)

theorem tk_chooseEnvs : ∀ n : Nat, Fixes Tracked (chooseEnvs n : M (List Nat))
  | 0 => by unfold chooseEnvs; tk_keeps
  | n + 1 => by
    have ih := tk_chooseEnvs n
    unfold chooseEnvs; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_chooseEnvs _)

/-! ### Raw system calls (`IR/Sem/Sys/Raw.lean`) -/

theorem tk_osReq {β : Type} (r : OSReq β) : Fixes Tracked (LHeap.osReq (H := Mem) w r) := by
  show Fixes Tracked (osReqPlain r : M β)
  cases r <;> (simp only [osReqPlain]; tk_keeps)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_osReq _)

theorem tk_onMain {α : Type} {x : M α} (hx : Fixes Tracked x) :
    Fixes Tracked (Sys.onMain x) := by
  unfold Sys.onMain; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| with_reducible refine tk_onMain ?_)

theorem tk_forM {α : Type} {f : α → M PUnit} (hf : ∀ a, Fixes Tracked (f a)) :
    ∀ xs : List α, Fixes Tracked (xs.forM f)
  | [] => Fixes.pure' _
  | x :: xs => Fixes.bind (hf x) fun _ => tk_forM hf xs
macro_rules | `(tactic| tk_leaf) => `(tactic| with_reducible refine tk_forM (fun _ => ?_) _)

theorem tk_draw {q : OS.Ask} : Fixes Tracked (Sys.draw q : M OS.Answer) := by
  unfold Sys.draw; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_draw)

theorem tk_ensureStarted {cfg : SemCfg} : Fixes Tracked (Sys.ensureStarted cfg : M Unit) := by
  unfold Sys.ensureStarted Sys.startAnswers; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_ensureStarted)

theorem tk_src {cfg : SemCfg} {p : Sys.Point} :
    Fixes Tracked (Sys.src cfg p : M (Option (List Nat))) := by
  unfold Sys.src; split <;> tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_src)

theorem tk_answer {cfg : SemCfg} {q : OS.Ask} : Fixes Tracked (Sys.answer cfg q : M OS.Answer) := by
  unfold Sys.answer; split <;> tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_answer)

theorem tk_rawWords : ∀ vs : List Val, Fixes Tracked (Sys.rawWords vs : M (List Nat))
  | [] => by rw [Sys.rawWords]; exact Fixes.pure' _
  | _ :: vs => by
    have ih := tk_rawWords vs
    rw [Sys.rawWords]; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_rawWords _)

theorem tk_rawDecode {mem : Bool} {num : Val} {args : List Val} :
    Fixes Tracked (Sys.rawDecode mem num args : M (OS.Linux.Call Val)) := by
  unfold Sys.rawDecode; tk_keeps
theorem tk_rawCopyIn {bulk : Option Nat} {p : Val} {n : Nat} :
    Fixes Tracked (Sys.rawCopyIn bulk p n : M (List UInt8)) := by
  unfold Sys.rawCopyIn; tk_keeps
theorem tk_rawCopyOut {bulk : Option Nat} {p : Val} {bs : List UInt8} :
    Fixes Tracked (Sys.rawCopyOut bulk p bs : M Unit) := by
  unfold Sys.rawCopyOut; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_rawDecode)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_rawCopyIn)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_rawCopyOut)

private theorem tk_rawOpsRun {cfg : SemCfg} {A R : Type} {sp : OS.Spec PosixExt A Val R} {a : A} :
    Fixes Tracked ((Sys.rawOps cfg).run sp a : M (Option R)) := by
  unfold Sys.rawOps OS.OSOps.run OS.OSOps.lockAll OS.OSOps.unlockAll OS.OSOps.peekAll
    OS.OSOps.putAll OS.OSOps.emitAll
  tk_keeps
private theorem tk_quietOpsRun {cfg : SemCfg} {A R : Type} {sp : OS.Spec PosixExt A Val R} {a : A} :
    Fixes Tracked ((Sys.quietOps cfg).run sp a : M (Option R)) := by
  unfold Sys.quietOps Sys.rawOps OS.OSOps.run OS.OSOps.lockAll OS.OSOps.unlockAll OS.OSOps.peekAll
    OS.OSOps.putAll OS.OSOps.emitAll
  tk_keeps
private theorem tk_inOpsRun {cfg : SemCfg} {A R : Type} {sp : OS.Spec PosixExt A Val R} {a : A} :
    Fixes Tracked ((Sys.inOps cfg).run sp a : M (Option R)) := by
  unfold Sys.inOps Sys.rawOps OS.OSOps.run OS.OSOps.lockAll OS.OSOps.unlockAll OS.OSOps.peekAll
    OS.OSOps.putAll OS.OSOps.emitAll
  tk_keeps
theorem tk_retOf {x : Option (OS.Linux.Next (OS.Linux.Call Val))} :
    Fixes Tracked (Sys.retOf x : M Sys.Ret) := by
  unfold Sys.retOf; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_rawOpsRun)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_quietOpsRun)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_inOpsRun)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_retOf)

theorem tk_rawSection {cfg : SemCfg} {c : OS.Linux.Call Val} :
    Fixes Tracked (Sys.rawSection cfg c : M Sys.Ret) := by
  unfold Sys.rawSection; tk_keeps
theorem tk_quietSection {cfg : SemCfg} {c : OS.Linux.Call Val} :
    Fixes Tracked (Sys.quietSection cfg c : M Sys.Ret) := by
  unfold Sys.quietSection; tk_keeps
theorem tk_inSection {cfg : SemCfg} {c : OS.Linux.Call Val} :
    Fixes Tracked (Sys.inSection cfg c : M Sys.Ret) := by
  unfold Sys.inSection; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_rawSection)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_quietSection)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_inSection)

theorem tk_rawQuiet {cfg : SemCfg} : ∀ k c, Fixes Tracked (Sys.rawQuiet cfg k c : M Sys.Ret)
  | 0, _ => by rw [Sys.rawQuiet]; tk_keeps
  | k + 1, _ => by
    have ih := tk_rawQuiet (cfg := cfg) k
    rw [Sys.rawQuiet]; tk_keeps
    all_goals exact ih _

theorem tk_rawCopying {cfg : SemCfg} {c : OS.Linux.Call Val} :
    Fixes Tracked (Sys.rawCopying cfg c : M Sys.Ret) := by
  have hQ := tk_rawQuiet (w := w) (cfg := cfg) Sys.rawFuel
  unfold Sys.rawCopying; tk_keeps
  all_goals exact hQ _
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_rawCopying)

theorem tk_sysRaw {cfg : SemCfg} {mem : Bool} {num : Val} {args : List Val} :
    Fixes Tracked (Sys.raw cfg mem num args : M Sys.Ret) := by
  have hQ := tk_rawQuiet (w := w) (cfg := cfg) Sys.rawFuel
  unfold Sys.raw Sys.rawWhole
  refine Fixes.bind tk_rawDecode fun _ => tk_onMain ?_
  tk_keeps
  all_goals exact hQ _
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_sysRaw)

set_option maxHeartbeats 4000000 in
theorem tk_intrinsicExec (i : Intrinsic) (args : List Val) (fty : FnTy) (cfg : SemCfg) :
    Fixes Tracked (i.exec args fty cfg) := by
  unfold Intrinsic.exec; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_intrinsicExec _ _ _ _)

/-! ### Setting up frames: `init` -/

theorem tk_func? (m : Module) (f : FnId) : Fixes Tracked (m.func? f) := by
  unfold Module.func?; tk_keeps
theorem tk_decl? (m : Module) (d : DeclId) : Fixes Tracked (m.decl? d) := by
  unfold Module.decl?; tk_keeps
theorem tk_block? (fn : Func) (l : Label) : Fixes Tracked (fn.block? l) := by
  unfold Func.block?; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_func? _ _)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_decl? _ _)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_block? _ _)
theorem tk_codeTy (m : Module) (c : Code) : Fixes Tracked (codeTy m c) := by
  unfold codeTy; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_codeTy _ _)
theorem tk_checkDerefBytes (what attr : String) (p : Ptr) (n : Nat) :
    Fixes Tracked (checkDerefBytes what attr p n) := by
  unfold checkDerefBytes; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_checkDerefBytes _ _ _ _)
/-- An attribute record's check at a boundary: its continuations (`do` join points) one at a time,
so that the walk does not unfold them at every branch. -/
theorem tk_checkAttrs (what : String) (a : ParamAttrs) (v : Val) :
    Fixes Tracked (checkAttrs what a v) := by
  unfold checkAttrs
  extract_lets md need jp
  have hjp : ∀ u, Fixes Tracked (jp u) := fun u => by
    refine Fixes.bind (tk_mdApplyPoison _ _) fun v => ?_
    dsimp only
    split
    · refine Fixes.bind (tk_ub _) fun _ => ?_
      split
      · rcases v with _ | _ | ⟨_ | _ | _⟩ <;> tk_keeps
      · exact Fixes.pure' _
    · split
      · rcases v with _ | _ | ⟨_ | _ | _⟩ <;> tk_keeps
      · exact Fixes.pure' _
  split
  · exact Fixes.bind (tk_unsupported _) hjp
  · exact hjp ()
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_checkAttrs _ _ _)
theorem tk_storeBackRead (p : Ptr) (n : Nat) : Fixes Tracked (storeBackRead p n) := by
  unfold storeBackRead; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_storeBackRead _ _)
/-- Whether a `byval` copy's source lies in memory the activation may not read
(`byvalForbidden`): a read of the state. -/
theorem tk_byvalForbidden (p : Ptr) (n al : Nat) : Fixes Tracked (byvalForbidden p n al) := by
  unfold byvalForbidden; simp only [checkForeign_mem]; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_byvalForbidden _ _ _)
theorem tk_abiCheck (what : String) (as : List ParamAttrs) (need : Nat) (p : Ptr) :
    Fixes Tracked (abiCheck what as need p) := by
  unfold abiCheck; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_abiCheck _ _ _ _)
theorem tk_checkDeref (what : String) (d n : Nat) (v : Val) (as : List ParamAttrs) (pend : Bool) :
    Fixes Tracked (checkDeref what d n v as pend) := by
  unfold checkDeref; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_checkDeref _ _ _ _ _ _)
theorem tk_poisonArg (n : Option Nat) (v : Val) : Fixes Tracked (poisonArg n v) := by
  unfold poisonArg; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_poisonArg _ _)
theorem tk_poisonParam (a : ParamAttrs) (u : Bool) (x : Option Val) :
    Fixes Tracked (poisonParam a u x) := by
  unfold poisonParam; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_poisonParam _ _ _)
theorem tk_freeCopy (v : Val) : Fixes Tracked (freeCopy v) := by
  unfold freeCopy; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_freeCopy _)
theorem tk_poisonDead (a : ParamAttrs) (u : Bool) (x : Val) :
    Fixes Tracked (poisonDead a u x) := by
  unfold poisonDead; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_poisonDead _ _ _)
theorem tk_argAtExit (a : ParamAttrs) (u : Bool) (x : Val) :
    Fixes Tracked (argAtExit a u x) := by
  unfold argAtExit; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_argAtExit _ _ _)
/-- `List.foldlM` of steps that keep the tracked part. -/
theorem tk_foldlM {γ δ : Type} {f : γ → δ → M γ} (hf : ∀ a b, Fixes Tracked (f a b)) :
    ∀ (l : List δ) (a : γ), Fixes Tracked (l.foldlM f a)
  | [], _ => Fixes.pure' _
  | b :: l, a => by
    rw [List.foldlM_cons]
    exact Fixes.bind (hf a b) fun c => tk_foldlM hf l c
theorem tk_checkAttrsAll (what : String) (as : List ParamAttrs) (md : ValMd) (v : Val)
    (pend : Bool) : Fixes Tracked (checkAttrsAll what as md v pend) := by
  unfold checkAttrsAll
  refine Fixes.bind (Fixes.forIn_list (fun _ _ => by tk_keeps)) fun _ => ?_
  refine Fixes.bind (tk_foldlM (fun _ _ => by tk_keeps) _ _) fun _ => ?_
  tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_checkAttrsAll _ _ _ _ _)
theorem tk_checkAbi (what : String) (as : List ParamAttrs) (v : Val) :
    Fixes Tracked (checkAbi what as v) := by
  unfold checkAbi; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_checkAbi _ _ _)
theorem tk_checkArg (what : String) (as : List ParamAttrs) (v : Val) :
    Fixes Tracked (checkArg what as v) := by
  unfold checkArg; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_checkArg _ _ _)
theorem tk_pushAct (a : FnAttrs) : Fixes Tracked (pushAct a) := by
  unfold pushAct; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_pushAct _)
theorem tk_poisonInitializes (pr : ParamShadow) :
    Fixes Tracked (poisonInitializes pr) := by
  unfold poisonInitializes; tk_keeps
theorem tk_bindRoots (cfg : SemCfg) (eff : MemEffects) (ps : List ParamAttrs) (args : List Val) :
    Fixes Tracked (bindRoots cfg eff ps args) := by
  unfold bindRoots; tk_keeps
theorem tk_checkFinalize (pr : ParamShadow) (x : Option Val) :
    Fixes Tracked (checkFinalize pr x) := by
  unfold checkFinalize; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_checkFinalize _ _)
theorem tk_finalizeInit (i : Nat) (x : Option Val) : Fixes Tracked (finalizeInit i x) := by
  unfold finalizeInit; tk_keeps
theorem tk_poisonRecorded (i : Nat) (a : ParamAttrs) (u : Bool) (x : Option Val) :
    Fixes Tracked (poisonRecorded i a u x) := by
  unfold poisonRecorded; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_bindRoots _ _ _ _)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_finalizeInit _ _)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_poisonRecorded _ _ _ _)
/-- The parameters' ends: recursion on the parameter attributes. -/
theorem tk_exitParams (fin u : Bool) (arg : Nat → Option Val) :
    ∀ (ps : List ParamAttrs) (i : Nat), Fixes Tracked (exitParams fin u arg ps i)
  | [], _ => by rw [exitParams]; tk_keeps
  | _ :: ps, i => by
    rw [exitParams]
    have := tk_exitParams fin u arg ps (i + 1)
    tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_exitParams _ _ _ _ _)
/-- The `norecurse` check walks the (finite) active call stack. -/
theorem tk_enterActive (m : Module) (f : FnId) : Fixes Tracked (enterActive m f) := by
  unfold enterActive; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_poisonInitializes _)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_enterActive _ _)
/-- A variadic callee's entry (`vaInit`, after `initFn`): the call's extra arguments taken from
the caller's note (`vaTakeCall`) and laid out (`vaPrep`), for the first `va_start` (`vaBuild`). -/
theorem tk_vaTakeCall :
    Fixes Tracked (vaTakeCall : M (Option (List (Ty × Option (Nat × Nat))))) := by
  unfold vaTakeCall; tk_keeps
theorem tk_vaPrep (fn : Func) (args : List Val) (ins : List (Ty × Option (Nat × Nat))) :
    Fixes Tracked (vaPrep fn args ins : M VaPrep) := by
  unfold vaPrep; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_vaTakeCall)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_vaPrep _ _ _)
theorem tk_initFn (cfg : SemCfg) (m : Module) (f : FnId) (args : List Val) (site : FnAttrs) :
    Fixes Tracked (initFn cfg m f args site) := by
  unfold initFn; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_initFn _ _ _ _ _)
theorem tk_vaInit (cfg : SemCfg) (m : Module) (f : FnId) (args : List Val) (site : FnAttrs) :
    Fixes Tracked (vaInit cfg m f args site) := by
  unfold vaInit; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_vaInit _ _ _ _ _)
/-- **Setting up a frame keeps the tracked part**: a defined function's activation pushes a frame
and allocates nothing on the heap; an environment frame is set up here and run by `envStep`. -/
theorem tk_init (cfg : SemCfg) (m : Module) (c : CallTarget) :
    Fixes Tracked (init cfg m c) := by
  unfold init; tk_keeps

/-! ### Defined functions' frames: `fnStep`, `fnResume` -/

theorem tk_popFrame : Fixes Tracked popFrame := by rw [popFrame_mem]; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_popFrame)
theorem tk_takeJump (fn : Func) (fr : FnFrame) (ρ : Env) (vis pushed : List Val) (j : Jump) :
    Fixes Tracked (takeJump fn fr ρ vis pushed j) := by
  unfold takeJump; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_takeJump _ _ _ _ _ _)
theorem tk_resolve (m : Module) (ρ : Env) (cl : Call) (c : Callee) :
    Fixes Tracked (c.resolve m ρ cl) := by
  unfold Callee.resolve; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_resolve _ _ _ _)
theorem tk_codeParamAttrs (m : Module) (c : Code) : Fixes Tracked (c.paramAttrs m) := by
  unfold Code.paramAttrs; tk_keeps
theorem tk_codeRetAttrs (m : Module) (c : Code) : Fixes Tracked (c.retAttrs m) := by
  unfold Code.retAttrs; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_codeParamAttrs _ _)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_codeRetAttrs _ _)
theorem tk_callTargetRetAttrs (m : Module) (t : CallTarget) :
    Fixes Tracked (t.retAttrs m) := by
  unfold CallTarget.retAttrs; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_callTargetRetAttrs _ _)
theorem tk_checkCallArgs (ρ : Env) (ps : List ParamAttrs) :
    ∀ (i : Nat) (as : List Arg), Fixes Tracked (checkCallArgs ρ ps i as)
  | _, [] => by unfold checkCallArgs; tk_keeps
  | i, ⟨_, _, _⟩ :: as => by
    have ih := tk_checkCallArgs ρ ps (i + 1) as
    unfold checkCallArgs; tk_keeps
theorem tk_checkStoreBacks : ∀ xs : List ArgPre, Fixes Tracked (checkStoreBacks xs)
  | [] => by unfold checkStoreBacks; tk_keeps
  | .val _ :: xs => by have ih := tk_checkStoreBacks xs; unfold checkStoreBacks; tk_keeps
  | .copy .. :: xs => by have ih := tk_checkStoreBacks xs; unfold checkStoreBacks; tk_keeps
  | .storeBack .. :: xs => by have ih := tk_checkStoreBacks xs; unfold checkStoreBacks; tk_keeps
  | .refused _ :: xs => by have ih := tk_checkStoreBacks xs; unfold checkStoreBacks; tk_keeps
/-- A refused argument's outcome, after every argument's UB (`raiseRefused`). -/
theorem tk_raiseRefused (pend : Option String) :
    ∀ xs : List ArgPre, Fixes Tracked (raiseRefused pend xs)
  | [] => by unfold raiseRefused; tk_keeps
  | .val _ :: xs => by have ih := tk_raiseRefused pend xs; unfold raiseRefused; tk_keeps
  | .copy .. :: xs => by have ih := tk_raiseRefused pend xs; unfold raiseRefused; tk_keeps
  | .storeBack .. :: xs => by have ih := tk_raiseRefused pend xs; unfold raiseRefused; tk_keeps
  | .refused _ :: _ => by unfold raiseRefused; tk_keeps
theorem tk_makeCopies (pre : List ArgPre) :
    ∀ xs : List ArgPre, Fixes Tracked (makeCopies pre xs)
  | [] => by unfold makeCopies; tk_keeps
  | .val _ :: xs => by have ih := tk_makeCopies pre xs; unfold makeCopies; tk_keeps
  | .copy .. :: xs => by have ih := tk_makeCopies pre xs; unfold makeCopies; tk_keeps
  | .storeBack .. :: xs => by have ih := tk_makeCopies pre xs; unfold makeCopies; tk_keeps
  | .refused _ :: _ => by unfold makeCopies; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_checkCallArgs _ _ _ _)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_checkStoreBacks _)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_raiseRefused _ _)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_makeCopies _ _)
theorem tk_chargeCopies (cfg : SemCfg) (n : Nat) : Fixes Tracked (chargeCopies cfg n : M Unit) := by
  unfold chargeCopies; tk_keeps
theorem tk_releaseCopies (n : Nat) : Fixes Tracked (releaseCopies n : M Unit) := by
  unfold releaseCopies; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_chargeCopies _ _)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_releaseCopies _)
theorem tk_evalCallArgs (cfg : SemCfg) (n : Nat) (ρ : Env) (ps : List ParamAttrs) (i : Nat)
    (as : List Arg) (pend : Option String) :
    Fixes Tracked (evalCallArgs cfg n ρ ps i as pend) := by
  unfold evalCallArgs; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_evalCallArgs _ _ _ _ _ _ _)
theorem tk_checkReturnedArgs (ret : Ty) (v : Val) :
    ∀ (as : List Arg) (xs : List Val), Fixes Tracked (checkReturnedArgs ret v as xs)
  | [], _ => by unfold checkReturnedArgs; tk_keeps
  | _ :: _, [] => by unfold checkReturnedArgs; tk_keeps
  | ⟨_, _, _⟩ :: as, _ :: xs => by
    have ih := tk_checkReturnedArgs ret v as xs
    unfold checkReturnedArgs; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_checkReturnedArgs _ _ _ _)
theorem tk_unwindArgs : ∀ (as : List Arg) (xs : List Val), Fixes Tracked (unwindArgs as xs)
  | [], _ => by unfold unwindArgs; tk_keeps
  | _ :: _, [] => by unfold unwindArgs; tk_keeps
  | ⟨_, _, _⟩ :: as, _ :: xs => by
    have ih := tk_unwindArgs as xs
    unfold unwindArgs; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_unwindArgs _ _)
theorem tk_unwindCopies : ∀ (as : List Arg) (xs : List Val), Fixes Tracked (unwindCopies as xs)
  | [], _ => by unfold unwindCopies; tk_keeps
  | _ :: _, [] => by unfold unwindCopies; tk_keeps
  | ⟨_, _, _⟩ :: as, _ :: xs => by
    have ih := tk_unwindCopies as xs
    unfold unwindCopies; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_unwindCopies _ _)
theorem tk_callResult (c : Call) (cr : ParamAttrs) (args : List Val) (v : Val)
    (late : CalleeLate) : Fixes Tracked (callResult c cr args v late) := by
  unfold callResult; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_callResult _ _ _ _ _)
theorem tk_checkInstEffect (ρ : Env) (i : Inst) : Fixes Tracked (checkInstEffect ρ i) := by
  unfold checkInstEffect; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_checkInstEffect _ _)
theorem tk_hideByval (fn : Func) (ρ : Env) (h : Bool) : Fixes Tracked (hideByval fn ρ h) := by
  unfold hideByval; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_hideByval _ _ _)
/-- The mark of the blocks a `tail` call hides from LLVM (`markNoModRef`): metadata only. -/
theorem tk_markNoModRef (h : Bool) : Fixes Tracked (markNoModRef h) := by
  unfold markNoModRef; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_markNoModRef _)
theorem tk_hideFrame (fn : Func) (ρ : Env) (h : Bool) : Fixes Tracked (hideFrame fn ρ h) := by
  unfold hideFrame; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_hideFrame _ _ _)
/-- The variadic notes of a call (`Sem/Step.lean`): a `tail` call's `va_*` tag check
(`vaTailTag`), the caller's note of the extra arguments (`vaNoteCall`), and its removal when the
callee leaves (`vaExit`). They change the activations only. -/
theorem tk_vaTailTag (fn : Func) (ρ : Env) (tl : Bool) (i : Intrinsic) (args : List Val) :
    Fixes Tracked (vaTailTag fn ρ tl i args : M Unit) := by
  unfold vaTailTag; tk_keeps
theorem tk_vaNoteCall (fty : FnTy) (code : Code) (args : List Arg) :
    Fixes Tracked (vaNoteCall fty code args : M Unit) := by
  unfold vaNoteCall; tk_keeps
theorem tk_vaExit (fn : Func) : Fixes Tracked (vaExit fn : M Unit) := by
  unfold vaExit; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_vaTailTag _ _ _ _ _)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_vaNoteCall _ _ _)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_vaExit _)
set_option maxHeartbeats 1000000 in
theorem tk_beginCall (cfg : SemCfg) (m : Module) (fn : Func) (ρ : Env) (c : Call) :
    Fixes Tracked (beginCall cfg m fn ρ c) := by
  unfold beginCall; tk_keeps
theorem tk_allocaStep (cfg : SemCfg) (ρ : Env) (st sd : Bool) (t : Ty) (cw : Nat)
    (n : Opd) (al : Nat) : Fixes Tracked (allocaStep cfg ρ st sd t cw n al) := by
  unfold allocaStep; tk_keeps
theorem tk_checkCasWrite (ρ : Env) (i : Inst) (v : Val) :
    Fixes Tracked (checkCasWrite ρ i v) := by
  cases i <;> unfold checkCasWrite <;> tk_keeps
theorem tk_leave (fn : Func) (ρ : Env) (r : Ret) : Fixes Tracked (leave fn ρ r) := by
  unfold leave; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_beginCall _ _ _ _ _)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_allocaStep _ _ _ _ _ _ _ _)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_checkCasWrite _ _ _)
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_leave _ _ _)
/-- **One instruction or terminator keeps the tracked part**: no instruction, intrinsic or
terminator allocates on the heap or registers an exit handler; only environment frames can
(`envStep`, `EnvFrame.resume`; `SvComp/EnvKeeps.lean`). -/
theorem tk_fnStep (cfg : SemCfg) (m : Module) (fr : FnFrame) :
    Fixes Tracked (fnStep cfg m fr) := by
  unfold fnStep; tk_keeps
theorem tk_padFor (m : Module) (fn : Func) (k : RetK) (e : Val) :
    Fixes Tracked (padFor m fn k e) := by
  unfold padFor; tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_padFor _ _ _ _)
/-- **Taking a callee's result back keeps the tracked part.** -/
theorem tk_fnResume (m : Module) (fr : FnFrame) (r : Ret) :
    Fixes Tracked (fnResume m fr r) := by
  unfold fnResume; tk_keeps

/-! ### Module initialisation -/

/-- `allocCode n u` allocates code blocks: a loop over a range. -/
theorem tk_allocCode (n : Nat) (u : Nat → Bool) : Fixes Tracked (allocCode n u) := by
  unfold allocCode
  dsimp only
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  tk_keeps
macro_rules | `(tactic| tk_leaf) => `(tactic| exact tk_allocCode _ _)

/-- **Module initialisation keeps the tracked part**: it allocates global and code blocks, fills
the address table and writes the initialisers. -/
theorem tk_initModule (m : Module) : Fixes Tracked (initModule m) := by
  unfold initModule
  tk_keeps
  -- the initialiser's value: `Const.eval` is no leaf of `tk_keeps` (operands are, `tk_opdEval`)
  exact tk_constEval _


end Walk

end SvComp
