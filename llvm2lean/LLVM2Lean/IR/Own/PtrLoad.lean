import LLVM2Lean.IR.Own.LoadCheck
import LLVM2Lean.IR.Own.Arr

/-!
# Loads of a pointer from owned memory

A `load ptr` reads 8 bytes and decodes them to a pointer: the fragments of a stored pointer give
it back with the roots it was stored with (`PPtr.decode`), so a pointer read from memory carries
the roots of the activations that stored it. Over owned bytes the walk meets it as `loadPtr`,
whose local specification owns the bytes it reads:

- **The answer** (`ptrAns`): the pointer the owned values of an alive block at `r` decode to. A
  pointer load reads one pointer's fragments in order, and bytes without a fragment, as they are
  (other fragments give their address bytes through the global part), so for those the answer
  does not depend on the global part (`ptrAns_indep`); an answer with provenance comes from them
  (`ptrAns_inOrder`). Nor does it depend on `r`'s roots (`ptrAns_retag`).
- **The load** inside an owned array (`ltripleL_loadPtr_ownArr`, and at the array's own pointer,
  `ltripleL_loadPtr_ownArr_base`): from the access guard and an answer with provenance it answers
  `ptrAns`, a term the rest of the walk can take apart; the bytes, the frame and the facts on the
  state are kept (`fixes_loadPtr`).
- **The steps around it**, lifted for `llvm_lvcgen`: `load ptr` itself (`Spec.exec_load_ptr`), the
  load's metadata on a pointer with an address (`Spec.valMd_apply_ptr`), the `null` constant
  (`Spec.const_null`), and the comparison with `null` (`triple_icmp_null`), decided by the pointer
  (`NullOr`: null, or an address other than 0) so that its answer does not depend on the state.
- **The verdict on a pointer read from memory** (`passesPtr_cons`): a read through it passes a
  state with one more activation on top when it passes the state below and the top activation
  lets it pass by its rights and shadows. The check is the policy's own (`PolRead`,
  `ltripleL_checkInstEffect_load_policed`): the native route reports the same UB as the
  whole-state step. A write through a pointer without root is admitted under a top activation
  that admits writes based on none of its parameters (`admitsWritePtr_foreign`). These two, and
  `NullBlk.congr`, are facts on the whole state, declared in `LLVM2Lean.IR`, not `LLVM2Lean.IR.Own`,
  so that whole-state proofs opening `LLVM2Lean.IR` find them; `NullBlk.congr` is also reachable by
  dot notation on a `NullBlk` hypothesis.
-/

open Std.WP Lean.Order

namespace LLVM2Lean.IR.Own

open LLVM2Lean FVM FVM.SemM FVM.Memory MemModel MProp LLVM2Lean.IR LLVM2Lean.IR.MemInst

section
variable [Who]

/-- **The pointer a load at `r` reads**, from the global part `g` and the owned cell values `f`
of an alive block: the 8 bytes at `r` decoded (`loadAns` at `ptr`). -/
def ptrAns (g : Glob) (r : Ptr) (f : BlockId × Nat → Option Byte) : PPtr :=
  PPtr.decode (g.toMem.loadBytes .ptr (readOwned r 8 f .alive))

/-- **Null, or a pointer with an address other than 0**, carrying no `inrange` window: what a
comparison with `null` decides by the pointer alone (`triple_icmp_null`). -/
def NullOr (m : Mem) (q : PPtr) : Prop :=
  q = .val Ptr.null ∨ ∃ p ad, q = .val p ∧ m.addrOf p = some ad ∧ ad ≠ 0 ∧ p.inrFree = true

omit [Who] in
/-- A pointer `NullOr` holds of has provenance. -/
theorem NullOr.val {m : Mem} {q : PPtr} (h : NullOr m q) : ∃ p, q = .val p := by
  rcases h with h | ⟨p, _, h, -⟩
  · exact ⟨_, h⟩
  · exact ⟨p, h⟩

omit [Who] in
/-- A pointer `NullOr` holds of is not poison. -/
theorem NullOr.ne_poison {m : Mem} {q : PPtr} (h : NullOr m q) : q ≠ .poison := by
  rintro rfl
  rcases h with h | ⟨_, _, h, -⟩ <;> cases h

end

section
variable {w : Who}

theorem loadAns_ptr (g : Glob) (r : Ptr) (f : BlockId × Nat → Option Byte) :
    loadAns g .ptr r f .alive = .ptr (ptrAns g r f) := rfl

/-- **The answer does not depend on the global part when the cells hold one pointer's fragments in
order, or no fragment**: a pointer load reads such bytes as they are (`Mem.loadBytes`, which gives
other fragments their addresses, read from the global part). -/
theorem ptrAns_indep (g g' : Glob) (r : Ptr) (f : BlockId × Nat → Option Byte)
    (h : Bytes.ptrInOrder 0 (readOwned r 8 f .alive) = true ∨
      ∀ b ∈ readOwned r 8 f .alive, ∀ p i s, b ≠ .frag p i s) :
    ptrAns g' r f = ptrAns g r f := by
  unfold ptrAns
  by_cases hi : Bytes.ptrInOrder 0 (readOwned r 8 f .alive) = true
  · simp only [Mem.loadBytes, loadBytesBy, hi, ↓reduceIte]
  · have hn := h.resolve_left hi
    simp only [Mem.loadBytes, loadBytesBy, hi, Bool.false_eq_true, ↓reduceIte]
    congr 1
    refine List.map_congr_left fun b hb => ?_
    cases b with
    | frag p i s => exact absurd rfl (hn _ hb p i s)
    | bits => rfl
    | unspec => rfl

/-- **An answer with provenance comes from one pointer's fragments in order**, which the global
part does not read (`ptrAns_indep`). -/
theorem ptrAns_inOrder {g : Glob} {r : Ptr} {f : BlockId × Nat → Option Byte} {p : Ptr}
    (h : ptrAns g r f = .val p) : Bytes.ptrInOrder 0 (readOwned r 8 f .alive) = true :=
  Fixed.ptrInOrder_of_decode_val (fx := g.toMem.fixedOf) h

/-- The answer over global parts with the same blocks is the same. -/
theorem ptrAns_congr {g g' : Glob} (hb : g'.blocks = g.blocks) (r : Ptr)
    (f : BlockId × Nat → Option Byte) : ptrAns g' r f = ptrAns g r f := by
  unfold ptrAns
  simp only [Glob.toMem, hb]
  rfl

/-- `NullOr` reads the blocks only. -/
theorem NullOr.congr {m m' : Mem} (hb : m'.blocks = m.blocks) {q : PPtr} (h : NullOr m q) :
    NullOr m' q := by
  rcases h with h | ⟨p, ad, rfl, had, h0, hi⟩
  · exact .inl h
  · exact .inr ⟨p, ad, rfl, by simpa [Mem.addrOf, Mem.meta?, hb] using had, h0, hi⟩

/-- The null block of a memory with the same blocks. -/
theorem _root_.LLVM2Lean.IR.NullBlk.congr {m m' : Mem} (hb : m'.blocks = m.blocks) (h : NullBlk m) : NullBlk m' := by
  obtain ⟨k, hk, h1, h2, h3⟩ := h
  exact ⟨k, by simpa [Mem.meta?, hb] using hk, h1, h2, h3⟩

/-- The answer reads the pointer's block and offset, not its roots. -/
theorem ptrAns_retag (g : Glob) (q : Ptr) (T : List Root) (d : Nat)
    (f : BlockId × Nat → Option Byte) : ptrAns g ({ q with tags := T }.add d) f = ptrAns g (q.add d) f :=
  rfl

/-- **A load of a pointer keeps the state** (`@[lkeeps]`, as `fixes_loadInt`). -/
@[lkeeps] theorem fixes_loadPtr {γ : Type} (f : St → γ) (q : PPtr) (a : Nat) :
    Fixes f (loadPtr q a) := by
  unfold loadPtr memRead getMem
  refine Fixes.bind (Fixes.bind Fixes.get' fun _ => Fixes.pure' _) fun m => ?_
  dsimp only
  cases m.loadU .ptr q a with
  | ok v => rw [liftExcept_ok]; exact Fixes.pure' v
  | error e => rw [liftExcept_error]; exact Fixes.throw' e

/-- **A load of a pointer inside an owned array**, `d` bytes into it (`llvm_lvcgen`'s form): from
a fact `Φ` on the state that gives the access guard, the load answers the pointer the 8 bytes
there decode to (`ptrAns`, with the roots it was stored with, over any global part `g₀`:
`ptrAns_indep`), a pointer with provenance (so one pointer's fragments in order, `ptrAns_inOrder`,
which need no refusal: `LoadOK.of_ptr`); the array, the frame `F` and `Φ` are kept; no error. -/
theorem ltripleL_loadPtr_ownArr {q : Ptr} {π : Perm} {bs : List Byte} {d a : Nat}
    (Φ : St → Prop) (g₀ : Glob)
    (hG : ∀ s, Φ s → AccessOK (globOf s.mem) (q.add d) 8 a .read) (F : LProp)
    (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event)
    (D : DivPost Event) (hd : d + 8 ≤ bs.length) (hnw : q.off.toNat + bs.length < 2 ^ 64)
    (hp : ∀ s, Φ s → ∃ p, ptrAns g₀ (q.add d) (arrCells q bs) = .val p) :
    LTriple stL (loadPtr (.val (q.add d)) a)
      (fun _ s _ r => Φ s ∧ (ownArr q π bs ∗ F) r)
      (fun v _ s _ r => v = .ptr (ptrAns g₀ (q.add d) (arrCells q bs)) ∧ Φ s ∧
        (ownArr q π bs ∗ F) r) QE D :=
  (ltripleL_load_ownArr (π := π) (t := .ptr) (a := a) rfl hd hnw Φ hG F QE D
    (fun s hs => LoadOK.of_ptr fun h => by
      obtain ⟨p, e⟩ := hp s hs
      rw [loadAns_ptr, ptrAns_indep g₀ _ _ _ (.inl (ptrAns_inOrder e)), e] at h
      cases h)).conseq
    (fun _ _ _ _ h => h)
    (fun v _ s _ _ ⟨⟨hv, hΦ⟩, hr⟩ => ⟨by
      obtain ⟨p, e⟩ := hp s hΦ
      rw [hv, loadAns_ptr, ptrAns_indep g₀ _ _ _ (.inl (ptrAns_inOrder e))], hΦ, hr⟩)
    (fun _ _ _ _ h => h)

/-- **A load of a pointer at the array's own pointer** (`ltripleL_loadPtr_ownArr` at `0`): a load
through a struct's pointer of its first field, before any `getelementptr`. -/
theorem ltripleL_loadPtr_ownArr_base {q : Ptr} {π : Perm} {bs : List Byte} {a : Nat}
    (Φ : St → Prop) (g₀ : Glob) (hG : ∀ s, Φ s → AccessOK (globOf s.mem) q 8 a .read)
    (F : LProp) (QE : SEAssn BlockId (BlockId × Nat) (Option Byte) Live Outcome St Event)
    (D : DivPost Event) (hd : 8 ≤ bs.length) (hnw : q.off.toNat + bs.length < 2 ^ 64)
    (hp : ∀ s, Φ s → ∃ p, ptrAns g₀ q (arrCells q bs) = .val p) :
    LTriple stL (loadPtr (.val q) a)
      (fun _ s _ r => Φ s ∧ (ownArr q π bs ∗ F) r)
      (fun v _ s _ r => v = .ptr (ptrAns g₀ q (arrCells q bs)) ∧ Φ s ∧ (ownArr q π bs ∗ F) r)
      QE D := by
  have h := ltripleL_loadPtr_ownArr (π := π) (d := 0) (a := a) Φ g₀
    (fun s hs => by rw [Ptr.add_zero]; exact hG s hs) F QE D (by omega) hnw
    (fun s hs => by rw [Ptr.add_zero]; exact hp s hs)
  rwa [Ptr.add_zero] at h

/-! ## The steps around the load, for `llvm_lvcgen` -/

/-- **`icmp eq ptr %q, null`, decided by the pointer**: for a pointer that is null or has an
address other than 0 (`NullOr`), given the null block (`NullBlk`) and that no live `captures`
keeps whether it is null private (`NullCmpFree`), whether it is null. A guarded step whose answer
does not read the state (`Spec.icmp_ptr_null` answers by the address). -/
theorem triple_icmp_null (q : PPtr) (Q : Val → SemM.Assn St Event)
    (E : SemM.EPost Outcome St Event) :
    Triple (icmpVal .eq false .ptr (.ptr q) (.ptr (.val Ptr.null)))
      ((fun _ s _ => NullBlk s.mem ∧ NullOr s.mem q ∧ NullCmpFree s q) ⊓
        Q (.int 1 (.val (BitVec.ofBool (decide (q = .val Ptr.null)))))) Q E := by
  refine ⟨fun o s h hp => ?_⟩
  simp only [meet_apply_3] at hp
  obtain ⟨⟨hn, hq, hc⟩, hQ⟩ := hp
  rcases hq with rfl | ⟨p, ad, rfl, had, h0, hi⟩
  · have hnull : (PPtr.val Ptr.null).addr? s.mem = some 0 := by
      obtain ⟨k, hk, hka, -⟩ := hn
      simp [Mem.addrOf, hk, hka, Ptr.null]
    refine icmp_null_eq Q E _ o s h hn (by rw [hnull]; rfl) rfl hc ?_
    rw [hnull]; simpa using hQ
  · refine icmp_null_eq Q E _ o s h hn (by simp [had]) hi hc ?_
    have hne : (PPtr.val p = .val Ptr.null) = False := by
      apply propext; refine ⟨fun he => ?_, False.elim⟩
      cases he; obtain ⟨k, hk, hka, -⟩ := hn
      simp [Mem.addrOf, Ptr.null, hk, hka] at had
      exact h0 had.symm
    have h0' : (ad == 0#64) = false := by simpa using h0
    simp only [PPtr.addr?_val, had]
    simpa [hne, h0'] using hQ

attribute [lspec_pres] Spec.exec_load_ptr Spec.valMd_apply_ptr Spec.const_null triple_icmp_null

/-! ## The verdict on a pointer read from memory -/

/-- **An access passes a state with one more activation on top** when it passes the state below
and the top activation lets it pass by its rights and shadows (`Act.passes`), the block's kind
unchanged: a load through a pointer read from memory, which the caller lets pass and the callee's
`memory(read)` lets pass as based on none of its parameters (`Act.passes_of_foreign`). -/
theorem _root_.LLVM2Lean.IR.passesPtr_cons {s₀ s : St} {a : Act} (hs : s.acts = a :: s₀.acts) {q : Ptr} {w : Bool}
    (h₀ : s₀.passesPtr q w = true) (ha : a.passes q.tags w = true)
    (hm : (s.mem.meta? q.blk).map (·.kind) = (s₀.mem.meta? q.blk).map (·.kind))
    (hen : s.addrs.errno = s₀.addrs.errno := by errno_free) :
    s.passesPtr q w = true := by
  have hen₀ := St.notErrno_of_passesPtr h₀
  have hen' : s.errnoAt q.blk = false := by
    rw [StG.errnoAt_congr hen q.blk hm]; exact hen₀
  have hsub : ∀ c ∈ s₀.acts, c ∈ s.acts := fun c hc => hs ▸ List.mem_cons_of_mem a hc
  have hlive : q.tags.all (Root.live s.acts) = true := List.all_eq_true.mpr fun r hr =>
    Root.live_mono hsub (List.all_eq_true.mp (St.live_of_passesPtr h₀) r hr)
  cases hk₀ : s₀.mem.meta? q.blk with
  | none =>
    have hk : s.mem.meta? q.blk = none := Mem.meta?_none_of_kind hk₀ hm
    simp [StG.passesPtr, hk, hlive, hen']
  | some k₀ =>
    obtain ⟨k, hk, hkk⟩ := Mem.meta?_some_of_kind hk₀ hm
    rw [St.passesPtr_of_meta hk₀ _ hen₀] at h₀
    rw [St.passesPtr_of_meta hk _ hen']
    simp only [StG.passesAt, Bool.and_eq_true] at h₀ ⊢
    refine ⟨hlive, ?_⟩
    rw [hs, List.all_cons, Bool.and_eq_true]
    refine ⟨Act.passesAt_of_passes ha _ _, List.all_eq_true.mpr fun c hc => ?_⟩
    rw [Act.passesAt_congr hkk]
    exact List.all_eq_true.mp h₀.2 c hc

/-- **A write through a pointer without root is admitted**, in a state whose top activation `a`
admits a write based on none of its parameters (`memory(write, …)`) above a caller whose
activations restrict nothing: a store through a pointer read from memory (a struct's buffer
field), which the activation notes when it tracks its writes (`polPass_noted`). -/
theorem _root_.LLVM2Lean.IR.admitsWritePtr_foreign {s₀ s : St} {a : Act} (hs : s.acts = a :: s₀.acts)
    (hu : s₀.untaggedFree = true) (ha : a.admitsWrite [] = true) {q : Ptr} (hq : q.tags = [])
    (hen : s.errnoAt q.blk = false := by errno_free) :
    s.admitsWritePtr q = true := by
  refine St.admitsWritePtr_of_admitsWrite ?_ hen
  rw [hq]
  simp only [StG.admitsWrite, List.all_nil, Bool.true_and, hs, List.all_cons, Bool.and_eq_true]
  refine ⟨ha, List.all_eq_true.mpr fun a' ha' => Act.admitsWrite_of_passes (Act.passes_of_laxFor ?_)⟩
  have := List.all_eq_true.mp hu a' ha'
  simpa [Act.laxFor, Act.lax] using this

end

end LLVM2Lean.IR.Own
