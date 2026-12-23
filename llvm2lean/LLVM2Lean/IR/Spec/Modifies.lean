import LLVM2Lean.IR.Spec.Call

/-!
# Modifies clauses

A callee's contract reaches its callers through `spec_of_contract_rel_total`: a postcondition
relating the final state to the pre-state `s₀` by a relation `Rel`. `St.Kept` is the relation of a
callee that writes nothing; a callee that writes cannot promise it, and its callers then lose every
memory fact. **`St.WritesOnly W`** is the relation of a callee that writes only inside the *write
set* `W`: every byte outside `W` of a block that existed before the call is unchanged, and every
such block keeps its metadata, up to the escape flag, which may be set.

* **Write sets** are byte ranges per block (`WSet`, `(block, first offset, length)`), not whole
  blocks, so that a caller keeps its facts about the unwritten part of a written block.
* **The cell part** (`Mem.WritesOnly`) is stated through the accessors `Mem.meta?` and
  `Mem.byteAt` only. Blocks allocated during the call are new and unconstrained. Every old block
  keeps its liveness, size, alignment, address, kind and its `tail`-call, `unnamed_addr` and label
  flags; its escape flag may only be set (`BlockMeta.KeptOrEscaped`): no access reads it, and a
  `ptrtoint` sets it (`St.writesOnlyR_expose`), as does every environment step, on the module's
  blocks, the null block included (`Mem.WritesOnly.of_escExt`). The facts it keeps are what the
  frame lemmas read: integer loads (`load_int`), pointer loads (`load_ptr`), access checks,
  addresses, and the predicates built on them (`IntArr.writesOnly`, `Room.writesOnly`,
  `PtrChain.writesOnly`).
* **What it excludes.** Frees: a callee that frees (`free`, `realloc`, an environment free) or
  hides a block of its caller changes that block's liveness or flag, so it has no modifies clause,
  for any `W` (`Mem.WritesOnly` keeps each old block's liveness and `hidden` flag). The writes of an
  external call: an environment step may write every escaped writable block (`Mem.envApply`), so
  its write set would have to name the escaped set at the call, a set computed from the state,
  where `W` is fixed before it. Facts that need more than bytes and metadata of blocks that
  existed: `Mem.Wf` (bytes at ids that are in neither memory are unconstrained), the absence of a
  block, and "`b` not escaped", which a frame across a later external call needs
  (`Mem.EnvClosed`).
* **The global part** (`St.GlobKept`, `Spec/Call.lean`) is its own structure, defined once for
  these relations and shared with the relations of callees entered with roots (`St.StackKept`
  extends it with `nextAct` only growing): frames, activations and active functions as `St.Kept`
  has them, the stack usage `Mem.used` equal (the frame pop restores it from the frame's `usedAt`,
  `popFrame_used`), and the root flag `tagged` only grows, as a call that binds roots (`bindRoots`)
  makes it. It constrains no other field of `St` (`nextAct` in the non-rooted relation, `envHeld`,
  `eh`, `atexit`, `ticks`, `addrs`), and neither part constrains `Mem.peak`. Liveness could sit in
  the separable part and the block flags in the global one instead.
* `St.Kept s s'` is the case of every write set, the empty one included (`St.Kept.writesOnly`), so
  every contract stated with `St.Kept` is an instance of `St.WritesOnly`, but not of the rooted
  `St.WritesOnlyR`: `St.Kept` does not say that `nextAct` grows.
* **Readers that escape.** `St.KeptR`, the relation of rooted readers (`Spec/Call.lean`), keeps
  the blocks equal, escape flag included: a reader that runs `ptrtoint` on a caller pointer is
  stated with `St.WritesOnlyR []` instead, which admits the escape (`InCallKept.inCallWR`,
  `InCallWR.expose`); every `St.KeptR` contract gives it too (`St.KeptR.writesOnlyR`).
* **Destinations whatever they hold.** A writer's destination is stated with `IntArrU` (room and
  writable slots, poison allowed: a fresh `alloca`), which every modifies clause keeps; the body
  grows the written prefix into an `IntArrW` (`IntArrW.store_snoc`).
* **Inside a rooted writer** (`InCallWR`), under any caller: stores inside `W`, writes noted for a
  `writeonly` parameter (`InCallWR.noteWriteViaR`) or marked for an `initializes` one
  (`InCallWR.markWriteVia`), calls with a smaller modifies clause.
-/

open Lean.Order Std.WP

namespace LLVM2Lean.IR

open LLVM2Lean FVM

/-! ## Write sets -/

/-- **A write set**: byte ranges `(b, x, n)`, the bytes `[x, x + n)` of block `b`. -/
abbrev WSet := List (BlockId × Nat × Nat)

namespace WSet

/-- Byte `o` of block `b` is in the write set `W`. -/
def covers (W : WSet) (b : BlockId) (o : Nat) : Bool :=
  W.any fun r => r.1 == b && decide (r.2.1 ≤ o) && decide (o < r.2.1 + r.2.2)

@[simp] theorem covers_nil (b : BlockId) (o : Nat) : covers [] b o = false := rfl

@[simp] theorem covers_cons (r : BlockId × Nat × Nat) (W : WSet) (b : BlockId) (o : Nat) :
    covers (r :: W) b o = ((r.1 == b && decide (r.2.1 ≤ o) && decide (o < r.2.1 + r.2.2)) ||
      covers W b o) := rfl

@[simp] theorem covers_append (W W' : WSet) (b : BlockId) (o : Nat) :
    covers (W ++ W') b o = (covers W b o || covers W' b o) := by
  simp [covers, List.any_append]

/-- A byte is outside a single range exactly when it is in another block or outside the offsets.
The offset cases are `omega`'s; the block case is not (`omega` ignores facts about `BlockId`, an
`abbrev` of `Nat`), so it is a separate disjunct. -/
theorem covers_single_eq_false {b b' : BlockId} {x n o : Nat} :
    covers [(b, x, n)] b' o = false ↔ (b ≠ b' ∨ o < x ∨ x + n ≤ o) := by
  simp only [covers_cons, covers_nil, Bool.or_false]
  by_cases hb : b = b' <;> by_cases h1 : x ≤ o <;> by_cases h2 : o < x + n <;> simp [hb, h1, h2] <;>
    omega

/-- `W` is included in `W'`, byte for byte. -/
def Sub (W W' : WSet) : Prop := ∀ b o, covers W b o = true → covers W' b o = true

theorem Sub.refl (W : WSet) : Sub W W := fun _ _ h => h

theorem Sub.trans {W₁ W₂ W₃ : WSet} (h₁ : Sub W₁ W₂) (h₂ : Sub W₂ W₃) : Sub W₁ W₃ :=
  fun b o h => h₂ b o (h₁ b o h)

theorem Sub.nil (W : WSet) : Sub [] W := fun _ _ h => by simp at h

theorem Sub.append_left (W W' : WSet) : Sub W (W ++ W') := fun _ _ h => by simp [h]

theorem Sub.append_right (W W' : WSet) : Sub W' (W ++ W') := fun _ _ h => by simp [h]

/-- A list included in another, range for range, is included in it byte for byte. -/
theorem Sub.of_subset {W W' : WSet} (h : ∀ r ∈ W, r ∈ W') : Sub W W' := by
  intro b o hc
  simp only [covers, List.any_eq_true] at hc ⊢
  obtain ⟨r, hr, he⟩ := hc
  exact ⟨r, h r hr, he⟩

/-- `W` covers byte `o` of block `b` when one of its ranges does. -/
theorem covers_of_mem {W : WSet} {r : BlockId × Nat × Nat} (hr : r ∈ W) {b : BlockId} {o : Nat}
    (hb : r.1 = b) (h1 : r.2.1 ≤ o) (h2 : o < r.2.1 + r.2.2) : covers W b o = true := by
  simp only [covers, List.any_eq_true]
  exact ⟨r, hr, by simp [hb, h1, h2]⟩

theorem Sub.append_of {W₁ W₂ W : WSet} (h₁ : Sub W₁ W) (h₂ : Sub W₂ W) : Sub (W₁ ++ W₂) W := by
  intro b o h
  simp only [covers_append, Bool.or_eq_true] at h
  exact h.elim (h₁ b o) (h₂ b o)

/-- A single range inside another range of `W` is included in `W`. -/
theorem Sub.single {W : WSet} {r : BlockId × Nat × Nat} (hr : r ∈ W) {b : BlockId} {x n : Nat}
    (hb : r.1 = b) (h1 : r.2.1 ≤ x) (h2 : x + n ≤ r.2.1 + r.2.2) : Sub [(b, x, n)] W := by
  intro b' o h
  have h' : b = b' ∧ x ≤ o ∧ o < x + n := by
    simpa only [covers_cons, covers_nil, Bool.or_false, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq, and_assoc] using h
  exact covers_of_mem hr (hb.trans h'.1) (by omega) (by omega)

/-- **The bytes `[x, x + n)` of block `b` are outside `W`**: the side condition of the frame
lemmas (`IntArr.writesOnly`). For a write set of one range it follows from a disjunction
(`avoids_single`): another block, or offsets `omega` separates. -/
def Avoids (W : WSet) (b : BlockId) (x n : Nat) : Prop :=
  ∀ o, x ≤ o → o < x + n → covers W b o = false

theorem Avoids.nil (b : BlockId) (x n : Nat) : Avoids [] b x n := fun _ _ _ => rfl

theorem Avoids.append {W W' : WSet} {b : BlockId} {x n : Nat} (h : Avoids W b x n)
    (h' : Avoids W' b x n) : Avoids (W ++ W') b x n := fun o h1 h2 => by
  simp [h o h1 h2, h' o h1 h2]

/-- A subrange of a range outside `W` is outside `W`. -/
theorem Avoids.mono {W : WSet} {b : BlockId} {x n y l : Nat} (h : Avoids W b x n) (h1 : x ≤ y)
    (h2 : y + l ≤ x + n) : Avoids W b y l := fun o ho1 ho2 => h o (by omega) (by omega)

/-- A smaller write set avoids more. -/
theorem Avoids.of_sub {W W' : WSet} {b : BlockId} {x n : Nat} (h : Avoids W' b x n) (hW : Sub W W') :
    Avoids W b x n := fun o h1 h2 => by
  cases hc : covers W b o
  · rfl
  · have := h o h1 h2
    rw [hW b o hc] at this; cases this

/-- **Outside a single range**: another block, or byte ranges that do not overlap. -/
theorem avoids_single {b b' : BlockId} {x n x' n' : Nat} (h : b' ≠ b ∨ x' + n' ≤ x ∨ x + n ≤ x') :
    Avoids [(b', x', n')] b x n := fun o h1 h2 =>
  covers_single_eq_false.mpr (by rcases h with h | h | h <;> first | exact Or.inl h | omega)

end WSet

/-! ## The cell part -/

/-- **`k'` is `k`, or `k` marked escaped**: the change a call may make to the metadata of a block
of its caller. `escaped` is read by the environment (`Mem.envCandidate`), by no memory access
(`Mem.check` reads liveness, the `tail`-call flag, kind, size and alignment; `Mem.resolveByte` the
address, `unnamed_addr` and label flags); set by `Mem.escape` and never cleared: at a `ptrtoint`
(`StG.expose`; "The `ptrtoint` always captures address and provenance of the pointer argument",
`LangRef c46feed:13518-13519`), and at every environment step (`Mem.envEscape` escapes every module
block, the null block included, so the first external call of a run marks block 0). -/
def BlockMeta.KeptOrEscaped (k k' : BlockMeta) : Prop := k' = k ∨ k' = { k with escaped := true }

namespace BlockMeta.KeptOrEscaped
variable {k k' : BlockMeta}

theorem refl (k : BlockMeta) : k.KeptOrEscaped k := .inl rfl

theorem trans {k₁ k₂ k₃ : BlockMeta} (h₁ : k₁.KeptOrEscaped k₂) (h₂ : k₂.KeptOrEscaped k₃) :
    k₁.KeptOrEscaped k₃ := by
  rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
  · exact .inl rfl
  all_goals exact .inr rfl

/-- Marking a block escaped is such a change. -/
theorem escape (k : BlockMeta) : k.KeptOrEscaped { k with escaped := true } := .inr rfl

theorem size (h : k.KeptOrEscaped k') : k'.size = k.size := by rcases h with rfl | rfl <;> rfl
theorem align (h : k.KeptOrEscaped k') : k'.align = k.align := by rcases h with rfl | rfl <;> rfl
theorem addr (h : k.KeptOrEscaped k') : k'.addr = k.addr := by rcases h with rfl | rfl <;> rfl
theorem kind (h : k.KeptOrEscaped k') : k'.kind = k.kind := by rcases h with rfl | rfl <;> rfl
theorem live (h : k.KeptOrEscaped k') : k'.live = k.live := by rcases h with rfl | rfl <;> rfl
theorem hidden (h : k.KeptOrEscaped k') : k'.hidden = k.hidden := by
  rcases h with rfl | rfl <;> rfl
theorem unnamed (h : k.KeptOrEscaped k') : k'.unnamed = k.unnamed := by
  rcases h with rfl | rfl <;> rfl
theorem label (h : k.KeptOrEscaped k') : k'.label = k.label := by rcases h with rfl | rfl <;> rfl

/-- The flag only grows. -/
theorem escaped (h : k.KeptOrEscaped k') (he : k.escaped = true) : k'.escaped = true := by
  rcases h with rfl | rfl
  · exact he
  · rfl

/-- Up to the flag, the metadata is kept (`BlockMeta.unesc`, `Sem/Havoc.lean`). -/
theorem unesc (h : k.KeptOrEscaped k') : k'.unesc = k.unesc := by rcases h with rfl | rfl <;> rfl

/-- Metadata equal up to the flag, with the flag only grown, is such a change (what `Mem.EscExt`,
the law of the environment's escape step, gives per block). -/
theorem of_unesc (h : k'.unesc = k.unesc) (he : k.escaped = true → k'.escaped = true) :
    k.KeptOrEscaped k' := by
  cases hk' : k'.escaped
  · have hk : k.escaped = false := by
      cases hk : k.escaped
      · rfl
      · exact absurd (he hk) (by simp [hk'])
    exact .inl (BlockMeta.eq_of_unesc h (hk'.trans hk.symm))
  · refine .inr (BlockMeta.eq_of_unesc (h.trans ?_) hk')
    cases k; rfl

end BlockMeta.KeptOrEscaped

/-- **A memory change that writes only inside `W`**, through the accessors: every block of `m`
keeps its metadata in `m'` up to the escape flag, which may be set (`BlockMeta.KeptOrEscaped`: no
block of `m` is freed, resized, re-placed or hidden, but a `ptrtoint` or an environment step may
mark it escaped), and every byte outside `W` of a block of `m` is unchanged. Blocks new in `m'` are
unconstrained. -/
structure Mem.WritesOnly (W : WSet) (m m' : Mem) : Prop where
  blocks : ∀ b k, m.meta? b = some k → ∃ k', m'.meta? b = some k' ∧ k.KeptOrEscaped k'
  bytes : ∀ b o, (m.meta? b).isSome → W.covers b o = false → m'.byteAt b o = m.byteAt b o

namespace Mem.WritesOnly

theorem refl (W : WSet) (m : Mem) : Mem.WritesOnly W m m :=
  ⟨fun _ k h => ⟨k, h, .refl k⟩, fun _ _ _ _ => rfl⟩

/-- A larger write set allows more. -/
theorem mono {W W' : WSet} {m m' : Mem} (h : Mem.WritesOnly W m m') (hW : W.Sub W') :
    Mem.WritesOnly W' m m' := by
  refine ⟨h.blocks, fun b o hb hc => h.bytes b o hb ?_⟩
  cases hw : W.covers b o
  · rfl
  · rw [hW b o hw] at hc; cases hc

/-- A block of `m` is still a block of `m'`. -/
theorem isSome {W : WSet} {m m' : Mem} (h : Mem.WritesOnly W m m') {b : BlockId}
    (hb : (m.meta? b).isSome) : (m'.meta? b).isSome := by
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hb
  obtain ⟨k', hk', -⟩ := h.blocks b k hk
  simp [hk']

/-- **A block of `m` keeps its kind** (`BlockMeta.KeptOrEscaped.kind`): what `StG.passesPtr`,
`ArgPassR` and `ArgNoteR` read of memory (their exemptions: own `alloca`s, constants read), so a
callee with a modifies clause keeps them (`StG.CallerPasses.writesOnlyR`). -/
theorem kind {W : WSet} {m m' : Mem} (h : Mem.WritesOnly W m m') {b : BlockId} {k : BlockMeta}
    (hk : m.meta? b = some k) : (m'.meta? b).map (·.kind) = (m.meta? b).map (·.kind) := by
  obtain ⟨k', hk', he⟩ := h.blocks b k hk
  rw [hk, hk']
  simp [he.kind]

/-- Two changes in sequence write only inside the union of their write sets. -/
theorem trans {W W' : WSet} {m₁ m₂ m₃ : Mem} (h₁ : Mem.WritesOnly W m₁ m₂)
    (h₂ : Mem.WritesOnly W' m₂ m₃) : Mem.WritesOnly (W ++ W') m₁ m₃ := by
  refine ⟨fun b k hk => ?_, fun b o hb hc => ?_⟩
  · obtain ⟨k₂, hk₂, e₂⟩ := h₁.blocks b k hk
    obtain ⟨k₃, hk₃, e₃⟩ := h₂.blocks b k₂ hk₂
    exact ⟨k₃, hk₃, e₂.trans e₃⟩
  · simp only [WSet.covers_append, Bool.or_eq_false_iff] at hc
    rw [h₂.bytes b o (h₁.isSome hb) hc.2, h₁.bytes b o hb hc.1]

/-- A change that keeps the blocks and contents writes only inside every write set. -/
theorem of_eq {W : WSet} {m m' : Mem} (hb : m'.blocks = m.blocks) (hc : m'.contents = m.contents) :
    Mem.WritesOnly W m m' :=
  ⟨fun b k h => ⟨k, by simpa only [Mem.meta?, hb] using h, .refl k⟩,
    fun b o _ _ => by simp only [Mem.byteAt, hc]⟩

/-- A change followed by one that keeps blocks and contents writes only inside the same set. -/
theorem congr_right {W : WSet} {m m₁ m₂ : Mem} (h : Mem.WritesOnly W m m₁)
    (hb : m₂.blocks = m₁.blocks) (hc : m₂.contents = m₁.contents) : Mem.WritesOnly W m m₂ :=
  ⟨fun b k hk => by simpa only [Mem.meta?, hb] using h.blocks b k hk,
    fun b o hb' hw => by simpa only [Mem.byteAt, hc] using h.bytes b o hb' hw⟩

/-- **Escape writes nothing**, for every write set (`Mem.EscExt`: the contents are kept, the
metadata up to the flag, and the flag only grows): `ptrtoint` (`Mem.writesOnly_escape`) and the
escape step of an external call (`Mem.escExt_envEscape`) are inside every modifies clause. -/
theorem of_escExt {m m' : Mem} (h : Mem.EscExt m m') (W : WSet := []) : Mem.WritesOnly W m m' := by
  refine ⟨fun b k hk => ?_, fun b o _ _ => h.byteAt b o⟩
  have hu := h.unesc b
  rw [hk] at hu
  cases hk' : m'.meta? b with
  | none => rw [hk'] at hu; cases hu
  | some k' =>
    rw [hk'] at hu
    refine ⟨k', rfl, .of_unesc (Option.some.inj hu) fun he => ?_⟩
    have := h.mono b (by simp [Mem.isEscaped, hk, he])
    simpa [Mem.isEscaped, hk'] using this

end Mem.WritesOnly

/-! ## Memory operations and a write set -/

namespace Mem

/-- Bytes whose raw view has no poison bit are data bytes without poison: no fragment, no
poison bit. -/
theorem bits_of_raw_zero : ∀ {bs : List Byte} {v : Nat}, Bytes.raw bs = some (v, 0) →
    ∀ b ∈ bs, ∃ y, b = .bits y 0
  | [], _, _, _, hb => by simp at hb
  | .bits x pm :: bs, _, h, b, hb => by
    cases hr : Bytes.raw bs with
    | none => simp [Bytes.raw, hr] at h
    | some r =>
      simp only [Bytes.raw, hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      have hpm : pm = 0 := BitVec.eq_of_toNat_eq (by simp; omega)
      have hr0 : r.2 = 0 := by omega
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨x, by rw [hpm]⟩
      · exact bits_of_raw_zero (v := r.1) (by rw [hr, ← hr0]) b hb
  | .frag .. :: _, _, h, _, _ => by simp [Bytes.raw] at h

/-- **`decode` of resolved bytes at `iN` is defined only if every byte is a data byte without a
poison bit**: one poison bit makes the value poison (the byte type's `bitcast` rule applied by
analogy, `LangRef c46feed:13694-13695`, `IR/Memory/Encode.lean`), and `decode` gives poison for a
fragment (`decode_int_frag`). This is about `decode`, not the load: an `iN` load first resolves
every fragment, to its address byte or to poison (`Mem.loadBytes`, `Mem.resolveByte`; by the same
analogy, `LangRef c46feed:13697-13698`), so an integer load of the bytes of a pointer into an
existing, named block is defined. -/
theorem bits_of_decode_int {w : Nat} {bs : List Byte} {x : BitVec w}
    (h : decode (.int w) bs = .int w (.val x)) : ∀ b ∈ bs, ∃ y, b = .bits y 0 := by
  simp only [decode, Val.int.injEq, true_and, heq_eq_eq] at h
  unfold PVal.decode at h
  split at h
  · rename_i v hr; exact bits_of_raw_zero hr
  · cases h

/-- **A byte resolves alike in a memory that kept every block's metadata up to the escape
flag**, if it resolved to a data byte: a pointer fragment resolves through its block's address and
`unnamed_addr` and label flags (`resolveByte`), and the block then exists. -/
theorem resolveByte_congr {m m' : Mem}
    (hm : ∀ b k, m.meta? b = some k → ∃ k', m'.meta? b = some k' ∧ k.KeptOrEscaped k')
    {x : Byte} {y : BitVec 8} (h : m.resolveByte x = .bits y 0) :
    m'.resolveByte x = m.resolveByte x := by
  cases x with
  | bits | unspec => rfl
  | frag p i =>
    cases hk : m.meta? p.blk with
    | none =>
      simp only [resolveByte_frag, unnamedAt, labelAt, addrOf, hk, Option.map_none,
        Option.getD_none] at h
      split at h <;> simp [Byte.poison] at h
    | some k =>
      obtain ⟨k', hk', e⟩ := hm _ _ hk
      simp only [resolveByte_frag, unnamedAt, labelAt, addrOf, hk, hk', Option.map_some,
        Option.getD_some, e.unnamed, e.label, e.addr]

/-- **A pointer load that is not poison reads its bytes alike in a memory that keeps the blocks**
(`resolveByte_congr`): one pointer's fragments in order as stored, every other byte as the data
the blocks of `m` give it (`Fixed.ptrLoad_bits`). -/
theorem loadBytes_ptr_congr {m m' : Mem}
    (hm : ∀ b k, m.meta? b = some k → ∃ k', m'.meta? b = some k' ∧ k.KeptOrEscaped k')
    {as : AddrSpace} {bs : List Byte} (hp : PPtr.decode (m.loadBytes (.ptr as) bs) as ≠ .poison) :
    m'.loadBytes (.ptr as) bs = m.loadBytes (.ptr as) bs := by
  by_cases hi : Bytes.ptrInOrder as bs = true
  · simp only [loadBytes, loadBytesBy, hi, ↓reduceIte]
  · have hb := Fixed.ptrLoad_bits (fx := m.fixedOf) hi hp
    simp only [loadBytes, loadBytesBy, hi, Bool.false_eq_true, ↓reduceIte]
    refine List.map_congr_left fun b hmem => ?_
    by_cases ha : b.argFrag = true
    · simp only [ha, ↓reduceIte]
    · obtain ⟨y, hy⟩ := hb b hmem
      simp only [ha, Bool.false_eq_true, ↓reduceIte] at hy ⊢
      exact resolveByte_congr hm hy

end Mem

namespace Mem.WritesOnly
variable {W : WSet} {m m' : Mem}

/-- **An access that succeeds before succeeds after**, on the block's metadata up to the escape
flag: `check` reads the liveness, the `tail`-call flag, the kind, size and alignment, not the flag;
for a read, on a block that is not dead: blocks new in `m'` may take a dead block's addresses, which
makes its read `unsupported` (`Mem.reused`). -/
theorem check_ok (h : Mem.WritesOnly W m m') {p : Ptr} {n a : Nat} {acc : Access} {k : BlockMeta}
    (hc : m.check p n a acc = .ok k) (hr : acc = .write ∨ k.live ≠ .dead) :
    ∃ k', m'.check p n a acc = .ok k' ∧ k.KeptOrEscaped k' := by
  obtain ⟨h0, hk, h1, h2, h3, h4, h5, h6, -⟩ := Mem.check_eq_ok_iff.mp hc
  obtain ⟨k', hk', e⟩ := h.blocks _ k hk
  have hro : k'.readOnly = k.readOnly := by simp only [BlockMeta.readOnly, e.kind]
  have hnd : k.live ≠ .dead := by
    rcases hr with hw | hd
    · rw [(h3 hw).1]; decide
    · exact hd
  refine ⟨k', Mem.check_eq_ok_iff.mpr ⟨h0, hk', ?_, ?_, ?_, ?_, ?_, h6, ?_⟩, e⟩
  · rw [e.live]; exact h1
  · rw [e.hidden]; exact h2
  · intro hw; rw [e.live, hro]; exact h3 hw
  · rw [e.size]; exact h4
  · rw [e.align]; exact h5
  · intro _
    simp only [Mem.reused, e.live]
    cases hkl : k.live <;> simp_all

/-- An access to a block of `m` that is not dead (`check_ok`) that fails before fails after, with
the same outcome. -/
theorem check_error (h : Mem.WritesOnly W m m') {p : Ptr} {n a : Nat} {acc : Access} {o : Outcome}
    (hb : (m.meta? p.blk).isSome) (hc : m.check p n a acc = .error o)
    (hnd : ∀ k, m.meta? p.blk = some k → k.live ≠ .dead) :
    m'.check p n a acc = .error o := by
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hb
  obtain ⟨k', hk', e⟩ := h.blocks _ k hk
  have hr : ∀ k₀, m.meta? p.blk = some k₀ → m'.reused k₀ = m.reused k₀ := fun k₀ hk₀ => by
    rw [Mem.reused_of_live_ne (hnd k₀ hk₀), Mem.reused_of_live_ne (hnd k₀ hk₀)]
  rcases e with rfl | rfl
  · rw [Mem.check_congr_reused n a acc (hk'.trans hk.symm) hr]; exact hc
  · -- The check reads the fixed fields and the liveness (`check_map_eq`), not the escape flag.
    have e1 := Mem.check_map_eq m p n a acc
    have e2 := Mem.check_map_eq m' p n a acc
    have hf : m'.fixedOf p.blk = m.fixedOf p.blk := by simp [Mem.fixedOf, hk, hk']
    have hl : m'.livenessOf p.blk = m.livenessOf p.blk := by
      simp [Mem.livenessOf, hk, hk', Mem.reused_of_live_ne, hnd k hk]
    rw [hc] at e1
    rw [hf, hl, ← e1] at e2
    cases h : m'.check p n a acc with
    | error e => rw [h] at e2; simpa [Except.map] using e2
    | ok k₂ => rw [h] at e2; simp [Except.map] at e2

theorem readBytes_eq (h : Mem.WritesOnly W m m') {b : BlockId} {o n : Nat}
    (hb : (m.meta? b).isSome) (hd : W.Avoids b o n) : m'.readBytes b o n = m.readBytes b o n :=
  Mem.readBytes_congr fun i hi => h.bytes b (o + i) hb (hd (o + i) (by omega) (by omega))

/-- The bytes an access reads outside `W` are kept (`Mem.bytesOf` reads the liveness, kept). -/
theorem bytesOf_eq (h : Mem.WritesOnly W m m') {k k' : BlockMeta} (e : k.KeptOrEscaped k')
    {q : Ptr} {n : Nat} (hq : (m.meta? q.blk).isSome) (hd : W.Avoids q.blk q.off.toNat n) :
    m'.bytesOf k' q n = m.bytesOf k q n := by
  unfold Mem.bytesOf
  rw [e.live]
  split
  · rfl
  · exact h.readBytes_eq hq hd

/-- **An integer load outside the write set reads the same value**: the access check reads the
block's metadata (kept up to the escape flag, which it does not read), the bytes are outside `W`
(kept), and a load that gave a defined integer resolved every pointer fragment it read through a
block of `m`, whose address and flags are kept (`Mem.bits_of_decode_int`,
`Mem.resolveByte_congr`). -/
theorem load_int (h : Mem.WritesOnly W m m') {w : Nat} {q : Ptr} {a : Nat} {x : BitVec w}
    (hl : m.load (.int w) (.val q) a = .ok (.int w (.val x)))
    (hd : W.Avoids q.blk q.off.toNat (Ty.int w).storeSize) :
    m'.load (.int w) (.val q) a = .ok (.int w (.val x)) := by
  cases ht : (Ty.int w).storable with
  | false => simp [Mem.load, ht, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hl
  | true =>
  cases hc : m.check q (Ty.int w).storeSize a .read with
  | error e =>
    rw [Mem.load] at hl
    simp only [Mem.deref_val, bind, Except.bind, ht, hc, ↓reduceIte] at hl
    cases hl
  | ok k =>
    have hk := (Mem.check_eq_ok_iff.mp hc).2.1
    -- the value read is defined, so the block is not dead (a dead block reads poison)
    have hnd : k.live ≠ .dead := fun hd => by
      rw [Mem.load_dead ht hc hd] at hl
      have hpos : 0 < (Ty.int w).storeSize := by
        simp only [Ty.storable, decide_eq_true_eq] at ht; rw [Ty.storeSize_int]; omega
      obtain ⟨y, hy⟩ := Mem.bits_of_decode_int (Except.ok.inj hl) Byte.poison
        (List.mem_replicate.mpr ⟨by omega, rfl⟩)
      simp [Byte.poison] at hy
    obtain ⟨k', hc', e⟩ := h.check_ok hc (.inr hnd)
    rw [Mem.load_eq ht hc] at hl
    rw [Mem.load_eq ht hc', h.bytesOf_eq e (by simp [hk]) hd]
    simp only [Mem.loadBytes, loadBytesBy] at hl ⊢
    rw [List.map_congr_left fun b hb => ?_]
    · exact hl
    · obtain ⟨y, hy⟩ := Mem.bits_of_decode_int (Except.ok.inj hl) _ (List.mem_map_of_mem hb)
      exact Mem.resolveByte_congr h.blocks hy

/-- A block of `m` keeps its address: `addrOf` reads only the block's metadata. -/
theorem addrOf_eq (h : Mem.WritesOnly W m m') {q : Ptr} (hq : (m.meta? q.blk).isSome) :
    m'.addrOf q = m.addrOf q := by
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hq
  obtain ⟨k', hk', e⟩ := h.blocks _ k hk
  simp only [Mem.addrOf, hk, hk', Option.map_some, e.addr]

/-- **A load outside the write set, at a type whose bytes are read as stored, reads the same
value**, defined or not, with no hypothesis on the value: the access check reads the block's
metadata (kept up to the escape flag, which it does not read), the bytes are outside `W` (kept),
and `hl` says the type reads them through no metadata (`Mem.loadBytes` resolves pointer fragments
at `iN` and floating-point types and at the integer and floating-point leaves of aggregates and
vectors, so `hl` is `rfl` at `ptr`, `bN` and the types without such leaves: `load_ptr`). The block must exist in `m`: a block allocated
during the call may sit at an id the caller's pointer names but could not access. It must not be
dead: a block allocated during the call may take a dead block's addresses (`Mem.reused`). -/
theorem load_eq_of_loadBytes (h : Mem.WritesOnly W m m') {t : Ty} {q : Ptr} {a : Nat}
    (hq : (m.meta? q.blk).isSome) (hd : W.Avoids q.blk q.off.toNat t.storeSize)
    (hl : ∀ bs, m'.loadBytes t bs = m.loadBytes t bs)
    (hnd : ∀ k, m.meta? q.blk = some k → k.live ≠ .dead) :
    m'.load t (.val q) a = m.load t (.val q) a := by
  cases ht : t.storable with
  | false => simp [Mem.load, ht, bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  | true =>
  cases hm : m.check q t.storeSize a .read with
  | ok k =>
    obtain ⟨k', hc', e⟩ := h.check_ok hm (.inr (hnd k (Mem.check_eq_ok_iff.mp hm).2.1))
    rw [Mem.load_eq ht hm, Mem.load_eq ht hc', hl, h.bytesOf_eq e hq hd]
  | error o =>
    rw [Mem.load, Mem.load]
    simp only [Mem.deref_val, bind, Except.bind, ht, hm, h.check_error hq hm hnd, ↓reduceIte]

/-- **A pointer load outside the write set reads the same pointer**, provenance and roots
included, when it is not poison in `m`: fragments that are not one pointer's in order give their
addresses, which the blocks of `m` keep (`Mem.loadBytes_ptr_congr`; a poison answer may come from
a fragment of a block `m` does not hold, which `m'` may). With `addrOf_eq`
and `Room.writesOnly` it frames a structure linked by pointers stored outside `W`
(`PtrChain.writesOnly`). -/
theorem load_ptr (h : Mem.WritesOnly W m m') {q : Ptr} {a : Nat} (hq : (m.meta? q.blk).isSome)
    (hd : W.Avoids q.blk q.off.toNat Ty.ptr.storeSize)
    (hnd : ∀ k, m.meta? q.blk = some k → k.live ≠ .dead)
    (hp : m.load .ptr (.val q) a ≠ .ok (.ptr .poison)) :
    m'.load .ptr (.val q) a = m.load .ptr (.val q) a := by
  have ht : Ty.ptr.storable = true := rfl
  cases hm : m.check q Ty.ptr.storeSize a .read with
  | ok k =>
    obtain ⟨k', hc', e⟩ := h.check_ok hm (.inr (hnd k (Mem.check_eq_ok_iff.mp hm).2.1))
    rw [Mem.load_eq ht hm] at hp ⊢
    rw [Mem.load_eq ht hc', h.bytesOf_eq e hq hd,
      Mem.loadBytes_ptr_congr h.blocks fun he => hp (by simp only [decode]; rw [he])]
  | error o =>
    rw [Mem.load, Mem.load]
    simp only [Mem.deref_val, bind, Except.bind, ht, hm, h.check_error hq hm hnd, ↓reduceIte]

/-- `load_ptr` from a load that succeeded (which gives the block's existence). -/
theorem load_ptr_ok (h : Mem.WritesOnly W m m') {q : Ptr} {a : Nat} {v : Val}
    (hl : m.load .ptr (.val q) a = .ok v) (hd : W.Avoids q.blk q.off.toNat Ty.ptr.storeSize)
    (hnd : ∀ k, m.meta? q.blk = some k → k.live ≠ .dead) (hv : v ≠ .ptr .poison) :
    m'.load .ptr (.val q) a = .ok v := by
  have hq : (m.meta? q.blk).isSome := by
    cases hc : m.check q Ty.ptr.storeSize a .read with
    | ok k => simp [(Mem.check_eq_ok_iff.mp hc).2.1]
    | error e =>
      have ht : Ty.ptr.storable = true := rfl
      rw [Mem.load] at hl
      simp only [Mem.deref_val, bind, Except.bind, ht, hc, ↓reduceIte] at hl
      cases hl
  rw [h.load_ptr hq hd hnd (by rw [hl]; exact fun e => hv (Except.ok.inj e))]; exact hl

end Mem.WritesOnly

/-- **Writing bytes writes only them.** -/
theorem Mem.writesOnly_writeBytes (m : Mem) (b : BlockId) (o : Nat) (bs : List Byte) :
    Mem.WritesOnly [(b, o, bs.length)] m (m.writeBytes b o bs) := by
  refine ⟨fun b' k hk => ⟨k, by simpa using hk, .refl k⟩, fun b' o' _ hw => ?_⟩
  rw [Mem.byteAt_writeBytes, dite_eq_right_iff.mpr]
  rintro ⟨rfl, h1, h2⟩
  rcases WSet.covers_single_eq_false.mp hw with h | h | h
  · exact absurd rfl h
  all_goals omega

/-- **A store writes only the bytes it stores**: `t.storeSize` of them at the pointer. -/
theorem Mem.writesOnly_store {m m' : Mem} {t : Ty} {q : Ptr} {v : Val} {a : Nat}
    (h : m.store t (.val q) v a = .ok m') :
    Mem.WritesOnly [(q.blk, q.off.toNat, t.storeSize)] m m' := by
  obtain ⟨q', k, hq, -, -, -, rfl⟩ := Mem.store_eq_ok h
  cases hq
  simpa [length_encode] using Mem.writesOnly_writeBytes m q.blk q.off.toNat (encode t v)

/-- **A store keeps every block's metadata** (it changes only the contents, `Mem.store_meta`): the
metadata part of its modifies clause, for every block, so with the kind that the effect checks'
exemptions read (`ArgPassR.congr`, `ArgNoteR.congr`, `ArgMark.congr`). -/
theorem Mem.meta?_store {m m' : Mem} {t : Ty} {p : PPtr} {v : Val} {a : Nat}
    (h : m.store t p v a = .ok m') (b : BlockId) : m'.meta? b = m.meta? b := by
  simp only [Mem.meta?, (Mem.store_meta h).1]

/-- **`alloca` writes nothing**: it adds a fresh block (`alloca_fresh`) and keeps the contents. -/
theorem Mem.writesOnly_alloca {m m' : Mem} {size align c : Nat} {d : Bool} {p : Ptr}
    (h : m.alloca size align d c = .ok (p, m')) (W : WSet := []) : Mem.WritesOnly W m m' := by
  have hf := (Mem.alloca_fresh h).2.1
  refine ⟨fun b k hk => ?_, fun b o _ _ => ?_⟩
  · exact ⟨k, by rw [Mem.meta?_alloca h (fun he => by rw [he, hf] at hk; cases hk)]; exact hk,
      .refl k⟩
  · obtain ⟨fr, frs, x, -, -, -, -, rfl⟩ := Mem.alloca_eq_ok h
    rfl

/-- **Marking a block escaped writes nothing** (`ptrtoint`, `StG.expose`), for every write set. -/
theorem Mem.writesOnly_escape (m : Mem) (b : BlockId) (W : WSet := []) :
    Mem.WritesOnly W m (m.escape b) :=
  .of_escExt (Mem.escExt_escape m b) W

/-- The bytes an access reads are as many as it asked for. -/
private theorem length_bytesOf' (m : Mem) (k : BlockMeta) (p : Ptr) (n : Nat) :
    (m.bytesOf k p n).length = n := by
  unfold Mem.bytesOf; split <;> simp

/-- **`Mem.memcpy`, the memory step of `llvm.memcpy`, writes only its destination range**, the
`len` bytes at `d` (none if `len = 0`; `LangRef c46feed:16660-16879`). Clang `-O1` emits the
intrinsic for a copy loop (B2's `copy` is compiled with `-fno-builtin` to avoid it). The
instruction does more than this step: its effect check on the source (`Intrinsic.exec`,
`checkEffect` on a read) masks the source's unmarked bytes when the source is based on an
`initializes` parameter (`Sem/State.lean`), so the copy holds poison there; the source itself is
not written. No `vcgen` spec of the intrinsic consumes this lemma. -/
theorem Mem.writesOnly_memcpy {m m' : Mem} {d s : Ptr} {len : Nat}
    (h : m.memcpy (.val d) (.val s) len = .ok m') : Mem.WritesOnly [(d.blk, d.off.toNat, len)] m m' := by
  by_cases hl : len = 0
  · simp [Mem.memcpy, hl] at h; subst h; exact .refl _ _
  obtain ⟨ks, kd, -, -, -, -, rfl⟩ := Mem.memcpy_eq_ok h hl
  have := Mem.writesOnly_writeBytes m d.blk d.off.toNat (m.bytesOf ks s len)
  rwa [length_bytesOf'] at this

/-- **`Mem.memmove`, the memory step of `llvm.memmove`, writes only its destination range** (as
`Mem.memcpy`, overlap allowed; the intrinsic's effect check on the source may also poison it, as
for `llvm.memcpy`). -/
theorem Mem.writesOnly_memmove {m m' : Mem} {d s : Ptr} {len : Nat}
    (h : m.memmove (.val d) (.val s) len = .ok m') :
    Mem.WritesOnly [(d.blk, d.off.toNat, len)] m m' := by
  by_cases hl : len = 0
  · simp [Mem.memmove, hl] at h; subst h; exact .refl _ _
  obtain ⟨ks, kd, -, -, rfl⟩ := Mem.memmove_eq_ok h hl
  have := Mem.writesOnly_writeBytes m d.blk d.off.toNat (m.bytesOf ks s len)
  rwa [length_bytesOf'] at this

/-- **`llvm.memset` writes only its destination range**, the `len` bytes at `d`. Clang `-O1` emits
it for a zero-fill loop. -/
theorem Mem.writesOnly_memset {m m' : Mem} {d : Ptr} {v : PVal 8} {len : Nat}
    (h : m.memset (.val d) v len = .ok m') : Mem.WritesOnly [(d.blk, d.off.toNat, len)] m m' := by
  by_cases hl : len = 0
  · simp [Mem.memset, hl, pure, Except.pure] at h; subst h; exact .refl _ _
  simp only [Mem.memset, hl, ite_false, Mem.deref_val, bind, Except.bind, pure, Except.pure] at h
  cases hd : m.check d len 1 .write with
  | error e => simp [hd] at h
  | ok kd =>
    simp only [hd, Except.ok.injEq] at h
    subst h
    have := Mem.writesOnly_writeBytes m d.blk d.off.toNat
      (List.replicate len (match v with | .val x => Byte.ofBits x | .poison => Byte.poison))
    rwa [List.length_replicate] at this

/-! ## Frames: facts outside the write set survive -/

section Frames
variable {W : WSet} {m m' : Mem} {w sz al : Nat} {p : Ptr} {xs : List (BitVec w)}

theorem Room.writesOnly {d : Nat} (h : Room m p d) (hW : Mem.WritesOnly W m m') : Room m' p d := by
  obtain ⟨h0, k, hk, h1, h2⟩ := h
  obtain ⟨k', hk', e⟩ := hW.blocks _ _ hk
  exact ⟨h0, k', hk', by rw [e.size]; exact h1, h2⟩

theorem NullBlk.writesOnly (h : NullBlk m) (hW : Mem.WritesOnly W m m') : NullBlk m' := by
  obtain ⟨k, hk, h1, h2, h3⟩ := h
  obtain ⟨k', hk', e⟩ := hW.blocks _ _ hk
  exact ⟨k', hk', e.addr.trans h1, e.unnamed.trans h2, e.label.trans h3⟩

/-- **The frame of an integer array across a modifies clause** (the analogue of `IntArr.congr`):
an array whose bytes `[p, p + |xs|·sz)` are outside `W` still holds `xs`. Each element's
`storeSize` bytes lie in its slot (`hsz`). -/
theorem IntArr.writesOnly (h : IntArr m w sz al p xs) (hW : Mem.WritesOnly W m m')
    (hsz : (Ty.int w).storeSize ≤ sz) (hd : W.Avoids p.blk p.off.toNat (xs.length * sz)) :
    IntArr m' w sz al p xs := by
  refine ⟨h.1.writesOnly hW, fun i hi => hW.load_int (h.load hi) ?_⟩
  rw [Ptr.add_blk, IntArrW.off_add h (Nat.le_of_lt hi)]
  have : (i + 1) * sz ≤ xs.length * sz := Nat.mul_le_mul_right _ hi
  rw [Nat.succ_mul] at this
  exact hd.mono (by omega) (by omega)

theorem IntArrW.writesOnly (h : IntArrW m w sz al p xs) (hW : Mem.WritesOnly W m m')
    (hsz : (Ty.int w).storeSize ≤ sz) (hd : W.Avoids p.blk p.off.toNat (xs.length * sz)) :
    IntArrW m' w sz al p xs :=
  ⟨h.1.writesOnly hW hsz hd, fun i hi => by
    obtain ⟨k, hk⟩ := h.2 i hi
    obtain ⟨k', hk', -⟩ := hW.check_ok hk (.inl rfl)
    exact ⟨k', hk'⟩⟩

theorem IntArrOrNull.writesOnly (h : IntArrOrNull m w sz al p xs) (hW : Mem.WritesOnly W m m')
    (hsz : (Ty.int w).storeSize ≤ sz) (hd : W.Avoids p.blk p.off.toNat (xs.length * sz)) :
    IntArrOrNull m' w sz al p xs := by
  rcases h with h | ⟨hp, hx, hn⟩
  · exact Or.inl (h.writesOnly hW hsz hd)
  · exact Or.inr ⟨hp, hx, hn.writesOnly hW⟩

/-- **An element is inside its array's bytes**: the bytes a store into element `i` writes are
in the range `[p, p + L·sz)` of an array of at most `L` elements. -/
theorem IntArr.sub_elem (h : IntArr m w sz al p xs) (hsz : (Ty.int w).storeSize ≤ sz) {i : Nat}
    (hi : i < xs.length) {L : Nat} (hL : xs.length ≤ L) :
    WSet.Sub [((p.add (i * sz)).blk, (p.add (i * sz)).off.toNat, (Ty.int w).storeSize)]
      [(p.blk, p.off.toNat, L * sz)] := by
  rw [Ptr.add_blk, IntArrW.off_add h (Nat.le_of_lt hi)]
  have : (i + 1) * sz ≤ L * sz := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.succ_mul] at this
  exact WSet.Sub.single (List.mem_singleton_self _) rfl (by dsimp only; omega)
    (by dsimp only; omega)

end Frames

/-! ## Writable arrays, whatever they hold: the destinations of writers

A writer's destination need not hold defined values. A fresh `alloca` holds poison (`Mem.alloca`
makes a block of poison bytes), and `llvm.lifetime.start` erases a stack block's contents again
(`Mem.lifetime`, docs: readings of LangRef, "Uninitialised memory reads as poison"; memory,
"llvm.lifetime.start and llvm.lifetime.end"), so the idiomatic C caller
(`int t[4]; copy(t, src, 4);`, `struct pt q; mkpt(&q, a, b);`) passes memory every element of which
loads as poison: no `IntArrW` holds there (its elements load as defined integers). **`IntArrU`**
says only what a store needs, room and a successful write check per element; a contract states its
destination with it, and its body grows the written prefix into an `IntArrW` store by store
(`IntArrW.store_snoc`). It reads the block's metadata only, so every modifies clause keeps it
(`IntArrU.writesOnly`), with no side condition on the write set. -/

/-- **`n` writable slots of `iw` at `p`, one every `sz` bytes, whatever they hold** (poison
included): room for all of them in `p`'s block (`Room`), and each slot's `storeSize` bytes pass a
write check at alignment `al`. `IntArrW` without the values (`IntArrU.of_intArrW`). -/
def IntArrU (m : Mem) (w sz al : Nat) (p : Ptr) (n : Nat) : Prop :=
  Room m p (n * sz) ∧
    ∀ i < n, ∃ k, m.check (p.add (i * sz)) (Ty.int w).storeSize al .write = .ok k

namespace IntArrU
variable {m m' : Mem} {w sz al : Nat} {p : Ptr} {n : Nat}

/-- An array with defined values is one whatever it holds. -/
theorem of_intArrW {xs : List (BitVec w)} (h : IntArrW m w sz al p xs) :
    IntArrU m w sz al p xs.length :=
  ⟨h.1.1, h.2⟩

/-- Fewer slots. -/
theorem mono (h : IntArrU m w sz al p n) {n' : Nat} (hn : n' ≤ n) : IntArrU m w sz al p n' :=
  ⟨h.1.mono (Nat.mul_le_mul_right _ hn), fun i hi => h.2 i (by omega)⟩

/-- The empty prefix is written: where `IntArrW.store_snoc` starts. -/
theorem intArrW_nil (h : IntArrU m w sz al p n) : IntArrW m w sz al p [] :=
  ⟨⟨h.1.mono (by simp), fun _ hi => absurd hi (Nat.not_lt_zero _)⟩,
    fun _ hi => absurd hi (Nat.not_lt_zero _)⟩

/-- `IntArrU` reads only the metadata of `p`'s block. -/
theorem congr (h : IntArrU m w sz al p n) (hm : m'.meta? p.blk = m.meta? p.blk) :
    IntArrU m' w sz al p n := by
  obtain ⟨⟨h0, k, hk, h1, h2⟩, hc⟩ := h
  exact ⟨⟨h0, k, hm.trans hk, h1, h2⟩, fun i hi => by
    rw [Mem.check_congr_write (m := m) (m' := m') (p := p.add (i * sz)) _ _ hm]; exact hc i hi⟩

/-- A store keeps it (`Mem.meta?_store`). -/
theorem store (h : IntArrU m w sz al p n) {t : Ty} {q : PPtr} {v : Val} {a : Nat}
    (hst : m.store t q v a = .ok m') : IntArrU m' w sz al p n :=
  h.congr (Mem.meta?_store hst p.blk)

/-- **The frame of a destination across a modifies clause**: whatever the write set, the slots
stay writable (`Mem.WritesOnly.check_ok`: metadata kept up to the escape flag). -/
theorem writesOnly {W : WSet} (h : IntArrU m w sz al p n) (hW : Mem.WritesOnly W m m') :
    IntArrU m' w sz al p n :=
  ⟨h.1.writesOnly hW, fun i hi => by
    obtain ⟨k, hk⟩ := h.2 i hi
    obtain ⟨k', hk', -⟩ := hW.check_ok hk (.inl rfl)
    exact ⟨k', hk'⟩⟩

/-- Slot `i` (up to one past the end) is `i * sz` bytes after `p`, without wrapping. -/
theorem off_add (h : IntArrU m w sz al p n) {i : Nat} (hi : i ≤ n) :
    (p.add (i * sz)).off.toNat = p.off.toNat + i * sz := by
  obtain ⟨-, k, -, -, h2⟩ := h.1
  apply Ptr.add_off_toNat
  have : i * sz ≤ n * sz := Nat.mul_le_mul_right _ hi
  omega

/-- **A store of a defined integer into slot `j` succeeds** (the write check passes, and a defined
`iw` value with `w > 0` is storable). -/
theorem store_ok (h : IntArrU m w sz al p n) (hw : 0 < w) {j : Nat} (hj : j < n) (x : BitVec w) :
    ∃ m', m.store (.int w) (.val (p.add (j * sz))) (.int w (.val x)) al = .ok m' := by
  obtain ⟨k, hk⟩ := h.2 j hj
  refine ⟨m.writeBytes (p.add (j * sz)).blk (p.add (j * sz)).off.toNat
    (encode (.int w) (.int w (.val x))), ?_⟩
  simp only [Mem.store, Mem.deref, bind, Except.bind, Ty.storable, hw, decide_true, Ty.admits,
    beq_self_eq_true, hk]
  rfl

end IntArrU

/-- **A store into the next slot grows the written prefix**: with the destination writable
(`IntArrU … n`), the prefix `ys` written (`IntArrW … ys`, `ys.length < n`), a store of `x` into slot
`ys.length` gives the prefix `ys ++ [x]`. The loop invariant of a writer filling its destination
from the start (`copy`), and the step of an out-parameter's setter (`mkpt`). -/
theorem IntArrW.store_snoc {m m' : Mem} {w sz al : Nat} {p : Ptr} {n : Nat} {ys : List (BitVec w)}
    (h : IntArrW m w sz al p ys) (hu : IntArrU m w sz al p n) (hlt : ys.length < n)
    (hsz : (Ty.int w).storeSize ≤ sz) {x : BitVec w}
    (hst : m.store (.int w) (.val (p.add (ys.length * sz))) (.int w (.val x)) al = .ok m') :
    IntArrW m' w sz al p (ys ++ [x]) := by
  have hu' := hu.store hst
  have hj := hu.off_add (Nat.le_of_lt hlt)
  refine ⟨⟨by simpa using (hu'.mono (Nat.succ_le_of_lt hlt)).1, fun i hi => ?_⟩, fun i hi => ?_⟩
  · simp only [List.length_append, List.length_singleton] at hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · rw [List.getElem_append_left hi, Mem.load_store_disjoint hst ?_]
      · exact h.1.load hi
      · have hoi := hu.off_add (i := i) (by omega)
        have : (i + 1) * sz ≤ ys.length * sz := Nat.mul_le_mul_right _ hi
        rw [Nat.succ_mul] at this
        right; right; omega
    · rw [List.getElem_append_right (Nat.le_refl _)]
      simpa using Mem.load_store_same hst
  · simp only [List.length_append, List.length_singleton] at hi
    exact hu'.2 i (by omega)

/-! ## Frames of structures linked by pointers -/

/-- **A chain of `k` nodes linked through a pointer field**: for `k = 0`, `p` is null; otherwise
`p` points to a node `q` with `N m q`, whose pointer field at offset `d` (loaded at alignment `al`)
heads the rest. The shape of a singly linked list: B2's `LSeg` is the chain at `d = 8`, `al = 8`
whose node predicate is its room for 16 bytes and its nonzero, root-free address. `N` says what a
node holds besides its link; a caller also states there where the nodes are, which is the footprint
`PtrChain.writesOnly` needs (`q.blk ≠ b` for a write set inside block `b`). -/
def PtrChain (N : Mem → Ptr → Prop) (d al : Nat) (m : Mem) : PPtr → Nat → Prop
  | p, 0 => p = .val Ptr.null
  | p, k + 1 => ∃ q : Ptr, p = .val q ∧ N m q ∧
      ∃ nx, m.load .ptr (.val (q.add d)) al = .ok (.ptr nx) ∧ PtrChain N d al m nx k

/-- A chain's head is null or a node: a pointer with provenance, never poison. -/
theorem PtrChain.ne_poison {N : Mem → Ptr → Prop} {d al : Nat} {m : Mem} :
    ∀ {p : PPtr} {k : Nat}, PtrChain N d al m p k → Val.ptr p ≠ .ptr .poison
  | _, 0, h => by rw [h]; nofun
  | _, _ + 1, ⟨_, hq, _⟩ => by rw [hq]; nofun

/-- A weaker node predicate (dropping a footprint conjunct, say). -/
theorem PtrChain.mono {N N' : Mem → Ptr → Prop} {d al : Nat} {m : Mem}
    (hN : ∀ q, N m q → N' m q) : ∀ {p : PPtr} {k : Nat}, PtrChain N d al m p k → PtrChain N' d al m p k
  | _, 0, h => h
  | _, _ + 1, ⟨q, hq, hn, nx, hl, hs⟩ => ⟨q, hq, hN q hn, nx, hl, PtrChain.mono hN hs⟩

/-- **Two chains from one head are one chain whose nodes satisfy both predicates**: each step's
node is the head, and the next head is what the link's load gives. So a caller may state a
footprint as a chain of its own (`PtrChain (fun _ q => q.blk ≠ b) d al m p k`: no node in block
`b`) beside the structure's, and join them for `PtrChain.writesOnly`. -/
theorem PtrChain.and {N N' : Mem → Ptr → Prop} {d al : Nat} {m : Mem} :
    ∀ {p : PPtr} {k : Nat}, PtrChain N d al m p k → PtrChain N' d al m p k →
      PtrChain (fun m q => N m q ∧ N' m q) d al m p k
  | _, 0, h, _ => h
  | _, _ + 1, ⟨q, hq, hn, nx, hl, hs⟩, ⟨q', hq', hn', nx', hl', hs'⟩ => by
    subst hq
    cases hq'
    rw [hl] at hl'
    cases hl'
    exact ⟨q, rfl, ⟨hn, hn'⟩, nx, hl, PtrChain.and hs hs'⟩

/-- **The frame of a linked structure across a modifies clause**: a chain whose links lie outside
`W` is still a chain after the call, the same nodes in the same order (`Mem.WritesOnly.load_ptr_ok`:
a pointer load outside `W` reads the same pointer). Each node's own facts cross by `hN`, which also
gives its link's 8 bytes outside `W`; for the facts, `Room.writesOnly`, `Mem.WritesOnly.addrOf_eq`
and the array frames. -/
theorem PtrChain.writesOnly {N N' : Mem → Ptr → Prop} {d al : Nat} {W : WSet} {m m' : Mem}
    (hW : Mem.WritesOnly W m m')
    (hN : ∀ q, N m q → N' m' q ∧ W.Avoids (q.add d).blk (q.add d).off.toNat Ty.ptr.storeSize ∧
      ∀ k, m.meta? (q.add d).blk = some k → k.live ≠ .dead) :
    ∀ {p : PPtr} {k : Nat}, PtrChain N d al m p k → PtrChain N' d al m' p k
  | _, 0, h => h
  | _, _ + 1, ⟨q, hq, hn, nx, hl, hs⟩ =>
    ⟨q, hq, (hN q hn).1, nx, hW.load_ptr_ok hl (hN q hn).2.1 (hN q hn).2.2 hs.ne_poison,
      PtrChain.writesOnly hW hN hs⟩

/-! ## The relation -/

/-- **A call from `s` to `s'` that writes only inside `W`**: its memory cells change only inside
`W` (`Mem.WritesOnly`: old blocks keep their metadata up to the escape flag), and the caller's
frames, activations, active functions and stack usage are kept and its root flag only grows
(`St.GlobKept`, `Spec/Call.lean`). Nothing else of `St` is constrained (`nextAct`, `envHeld`: see
the module doc). The modifies clause of a contract, through `spec_of_contract_rel_total`. -/
structure St.WritesOnly (W : WSet) (s s' : St) : Prop where
  cells : Mem.WritesOnly W s.mem s'.mem
  glob : St.GlobKept s s'

namespace St.WritesOnly

theorem refl (W : WSet) (s : St) : St.WritesOnly W s s :=
  ⟨Mem.WritesOnly.refl W s.mem, St.GlobKept.refl s⟩

theorem mono {W W' : WSet} {s s' : St} (h : St.WritesOnly W s s') (hW : W.Sub W') :
    St.WritesOnly W' s s' :=
  ⟨h.cells.mono hW, h.glob⟩

theorem trans {W W' : WSet} {s₁ s₂ s₃ : St} (h₁ : St.WritesOnly W s₁ s₂)
    (h₂ : St.WritesOnly W' s₂ s₃) : St.WritesOnly (W ++ W') s₁ s₃ :=
  ⟨h₁.cells.trans h₂.cells, h₁.glob.trans h₂.glob⟩

theorem untaggedFree {W : WSet} {s s' : St} (h : St.WritesOnly W s s') :
    s'.untaggedFree = s.untaggedFree :=
  h.glob.untaggedFree

end St.WritesOnly

/-- **`St.Kept` is the modifies clause of every write set**, the empty one included: every
contract stated with `St.Kept` is an instance of `St.WritesOnly`. -/
theorem St.Kept.writesOnly {s s' : St} (h : St.Kept s s') (W : WSet := []) :
    St.WritesOnly W s s' :=
  ⟨Mem.WritesOnly.of_eq h.blocks h.contents, .of_kept h⟩

/-- A call that writes only inside `W` keeps a caller's `NoAllocaFrame`, around the facts `A'`
that follow from `A` across it (`IntArr.writesOnly` for the arrays outside `W`, the callee's
postcondition for those inside). -/
theorem NoAllocaFrame.writesOnly {A A' : Mem → Prop} {W : WSet} {s s' : St}
    (h : NoAllocaFrame A s) (hA : A s.mem → A' s'.mem) (hk : St.WritesOnly W s s') :
    NoAllocaFrame A' s' := by
  obtain ⟨fr, frs, hf, he⟩ := h.2.1
  exact ⟨hA h.1, ⟨fr, frs, hk.glob.frames.trans hf, he⟩, hk.untaggedFree.trans h.2.2⟩

/-! ## Inside a call that writes -/

/-- **Inside a call from `s₀` that has written only inside `W`** and allocated nothing it still
owns: one frame and one activation above the caller's, the root flag at least the caller's
(`St.GlobAbove`), and the caller's memory changed only inside `W` (`Mem.WritesOnly`). The invariant
of the body of a function without `alloca` whose contract is `St.WritesOnly W` (`InCallW.exit`); a
function that writes nothing keeps `InCall`, which is the case of every `W` (`InCall.inCallW`). -/
structure InCallW (W : WSet) (s₀ s : St) : Prop extends St.GlobAbove s₀ s where
  cells : Mem.WritesOnly W s₀.mem s.mem

/-- Entering a call is inside it (with `Module.call_of_body_unrooted`, whose body precondition
gives `InCall`). -/
theorem InCall.inCallW {s₀ s : St} (h : InCall s₀ s) (W : WSet) : InCallW W s₀ s :=
  ⟨⟨h.frames, h.acts, h.active, fun ht => h.tagged ▸ ht, h.usedAt, h.errno⟩,
    Mem.WritesOnly.of_eq h.blocks h.contents⟩

namespace InCallW
variable {W : WSet} {s₀ s : St}

theorem enter (cfg : SemCfg) (f : FnId) (a : FnAttrs) (W : WSet) (s₀ : St) :
    InCallW W s₀ (enterSt cfg f a s₀) :=
  (InCall.enter cfg f a s₀).inCallW W

/-- A larger write set allows more. -/
theorem mono (h : InCallW W s₀ s) {W' : WSet} (hW : W.Sub W') : InCallW W' s₀ s :=
  { h with cells := h.cells.mono hW }

/-- **A memory change inside `W`** (a store into `W`, `InCallW.store`) keeps the state inside
the call. -/
theorem setMem (h : InCallW W s₀ s) {W' : WSet} {m : Mem} (hm : Mem.WritesOnly W' s.mem m)
    (hW : W'.Sub W) (hf : m.frames = s.mem.frames) : InCallW W s₀ (s.setMem m) :=
  ⟨⟨by simpa [hf] using h.frames, h.acts, h.active, h.tagged, by simpa [hf] using h.usedAt,
    h.errno⟩, (h.cells.trans hm).mono (WSet.Sub.append_of (.refl W) hW)⟩

/-- **A store inside `W`** keeps the state inside the call: its `t.storeSize` bytes at `q` are
in `W`. -/
theorem store (h : InCallW W s₀ s) {m : Mem} {t : Ty} {q : Ptr} {v : Val} {a : Nat}
    (hst : s.mem.store t (.val q) v a = .ok m) (hW : WSet.Sub [(q.blk, q.off.toNat, t.storeSize)] W) :
    InCallW W s₀ (s.setMem m) :=
  h.setMem (Mem.writesOnly_store hst) hW (Mem.store_meta hst).2

/-- A call inside the call that writes only inside `W'` (with `W'` in `W`) keeps the state inside
the call. -/
theorem writesOnly (h : InCallW W s₀ s) {W' : WSet} {s' : St} (hk : St.WritesOnly W' s s')
    (hW : W'.Sub W) : InCallW W s₀ s' :=
  ⟨h.toGlobAbove.kept hk.glob, (h.cells.trans hk.cells).mono (WSet.Sub.append_of (.refl W) hW)⟩

/-- **The `ret` of a call that wrote only inside `W`**: popping a frame that owns no block gives
the caller its state back up to `W`, as `St.WritesOnly W` sees it. -/
theorem exit (h : InCallW W s₀ s) {m : Mem} (ht : TopFrameEmpty s.mem)
    (hp : s.mem.popFrame = .ok m) :
    St.WritesOnly W s₀
      (((s.setMem m).setActive (s.setMem m).active.tail).setActs (s.setMem m).acts.tail) := by
  obtain ⟨hb, hc⟩ := popFrame_of_empty ht hp
  exact ⟨h.cells.congr_right hb hc, h.toGlobAbove.exit hp⟩

end InCallW

/-! ## The caller rule -/

/-- **A contract with a modifies clause as a call-site spec** (`spec_of_contract_rel_total` with
`Rel s₀ s := St.WritesOnly W s₀ s ∧ Post s`): a contract stated for every pre-state `s₀`, pinning
the result to `R`, writing only inside `W` and establishing `Post` (the written bytes' new
values), gives the transformer-style spec: the caller continues at `R` from every state that
writes only inside `W` from its own and satisfies `Post`. The caller's facts outside `W` follow
by the frame lemmas (`IntArr.writesOnly`, `PtrChain.writesOnly`, `NoAllocaFrame.writesOnly`). -/
theorem spec_of_contract_writes_total {α : Type} {x : M α} {P : SemM.Assn St Event} {R : α}
    {W : WSet} {Post : St → Prop}
    (h : ∀ s₀, Triple x (fun o s h => s = s₀ ∧ P o s h)
      (fun r _ s _ => r = R ∧ St.WritesOnly W s₀ s ∧ Post s) ((fun _ _ _ => False), DivPost.total))
    (Q : α → SemM.Assn St Event) (EU : Outcome → St → List Event → Prop) :
    Triple x (P ⊓ fun o s _ => ∀ s' h', St.WritesOnly W s s' → Post s' → Q R o s' h') Q
      (EU, DivPost.total) :=
  ⟨fun o s hist hp => by
    simp only [meet_apply_3] at hp
    exact (spec_of_contract_rel_total (Rel := fun s₀ s => St.WritesOnly W s₀ s ∧ Post s) h Q EU).le_wp
      o s hist (by simp only [meet_apply_3]; exact ⟨hp.1, fun s' h' hr => hp.2 s' h' hr.1 hr.2⟩)⟩

/-! ## Modifies clauses of callees entered with roots (default `-O1`)

A callee whose arguments get roots (`Module.call_of_body_argsR`) takes an activation id
(`nextAct` grows) and sets the root flag; a caller that makes a second rooted call needs its ids
fresh again (`StG.IdsBelow`), which needs `nextAct` monotone (`StG.IdsBelow.stackKept`).
`St.GlobKept` does not say it, so the relation of such a callee is the cell part with
`St.StackKept` (`St.GlobKept` and `nextAct` monotone): `St.WritesOnlyR`. It implies
`St.WritesOnly` (`St.WritesOnlyR.toWritesOnly`), and the frame lemmas apply through its cell part
(`IntArr.writesOnly h.cells …`). The body invariant is `InCallWR`: `InCallR` (entry's) with the
cell part (`InCallW`'s). -/

/-- **A call entered with roots from `s` to `s'` that writes only inside `W`**: its memory cells
change only inside `W` (`Mem.WritesOnly`), and the caller's stack is kept (`St.StackKept`: frames,
activations, active functions and stack usage equal, the root flag and the next activation id only
grown). -/
structure St.WritesOnlyR (W : WSet) (s s' : St) : Prop where
  cells : Mem.WritesOnly W s.mem s'.mem
  stack : St.StackKept s s'

namespace St.WritesOnlyR

theorem refl (W : WSet) (s : St) : St.WritesOnlyR W s s :=
  ⟨Mem.WritesOnly.refl W s.mem, St.StackKept.refl s⟩

theorem mono {W W' : WSet} {s s' : St} (h : St.WritesOnlyR W s s') (hW : W.Sub W') :
    St.WritesOnlyR W' s s' :=
  ⟨h.cells.mono hW, h.stack⟩

theorem trans {W W' : WSet} {s₁ s₂ s₃ : St} (h₁ : St.WritesOnlyR W s₁ s₂)
    (h₂ : St.WritesOnlyR W' s₂ s₃) : St.WritesOnlyR (W ++ W') s₁ s₃ :=
  ⟨h₁.cells.trans h₂.cells, h₁.stack.trans h₂.stack⟩

/-- The relation without the activation ids: the modifies clause `St.WritesOnly`. -/
theorem toWritesOnly {W : WSet} {s s' : St} (h : St.WritesOnlyR W s s') : St.WritesOnly W s s' :=
  ⟨h.cells, h.stack.toGlobKept⟩

theorem untaggedFree {W : WSet} {s s' : St} (h : St.WritesOnlyR W s s') :
    s'.untaggedFree = s.untaggedFree :=
  h.stack.untaggedFree

/-- The ids stay fresh across the call: what a second rooted call needs of its caller. -/
theorem idsBelow {W : WSet} {s s' : St} (h : St.WritesOnlyR W s s') (hi : s.IdsBelow) :
    s'.IdsBelow :=
  hi.stackKept h.stack

/-- `St.WritesOnly` with `nextAct` monotone is `St.WritesOnlyR`. -/
theorem of_writesOnly {W : WSet} {s s' : St} (h : St.WritesOnly W s s')
    (hn : s.nextAct ≤ s'.nextAct) : St.WritesOnlyR W s s' :=
  ⟨h.cells, ⟨h.glob, hn⟩⟩

end St.WritesOnlyR

/-- **`St.KeptR` is the rooted modifies clause of every write set**, the empty one included (a
rooted callee that writes nothing: `sum`). -/
theorem St.KeptR.writesOnlyR {s s' : St} (h : St.KeptR s s') (W : WSet := []) :
    St.WritesOnlyR W s s' :=
  ⟨Mem.WritesOnly.of_eq h.blocks h.contents, h.toStackKept⟩

/-- **A call that writes only inside a write set keeps `StG.CallerPasses`** for a pointer to a block
that exists (`StG.CallerPasses.stackKept`, `Mem.WritesOnly.kind`): what a writing callee (`add_all`,
`copy`) leaves the next callee of its caller. -/
theorem StG.CallerPasses.writesOnlyR {s s' : St} {q : Ptr} {w : Bool} (h : s.CallerPasses q w)
    {W : WSet} (hk : St.WritesOnlyR W s s') {k : BlockMeta} (hq : s.mem.meta? q.blk = some k)
    (hen : s'.addrs.errno = s.addrs.errno := by errno_free) :
    s'.CallerPasses q w :=
  h.stackKept hk.stack (hk.cells.kind hq) hen

/-- **Inside a call of `f` from `s₀` entered with or without roots that has written only inside
`W`** and allocated nothing it still owns: `InCallR` (one frame and one activation above the
caller's, `f` on top of the active functions, roots and ids only grown) and the caller's memory
changed only inside `W` (`Mem.WritesOnly`, as `InCallW`). The invariant of the body of a function
without `alloca` whose contract is `St.WritesOnlyR W` (`InCallWR.exit`). -/
structure InCallWR (f : FnId) (W : WSet) (s₀ s : St) : Prop extends InCallR f s₀ s where
  cells : Mem.WritesOnly W s₀.mem s.mem

namespace InCallWR
variable {f : FnId} {W : WSet} {s₀ s : St}

/-- At the entry: inside the call, the caller's blocks and contents (entering pushes a frame). -/
theorem enter (h : InCallR f s₀ s) (hb : s.mem.blocks = s₀.mem.blocks)
    (hc : s.mem.contents = s₀.mem.contents) (W : WSet) : InCallWR f W s₀ s :=
  { h with cells := Mem.WritesOnly.of_eq hb hc }

/-- Without the activation ids and `f`: `InCallW`. -/
theorem toInCallW (h : InCallWR f W s₀ s) : InCallW W s₀ s :=
  ⟨h.toGlobAbove, h.cells⟩

/-- A larger write set allows more. -/
theorem mono (h : InCallWR f W s₀ s) {W' : WSet} (hW : W.Sub W') : InCallWR f W' s₀ s :=
  { h with cells := h.cells.mono hW }

/-- **A memory change inside `W`** keeps the state inside the call. -/
theorem setMem (h : InCallWR f W s₀ s) {W' : WSet} {m : Mem} (hm : Mem.WritesOnly W' s.mem m)
    (hW : W'.Sub W) (hf : m.frames = s.mem.frames) : InCallWR f W s₀ (s.setMem m) :=
  ⟨⟨⟨by simpa [hf] using h.frames, h.acts, h.active, h.tagged, by simpa [hf] using h.usedAt,
    h.errno⟩, h.top, h.nextAct⟩,
    (h.cells.trans hm).mono (WSet.Sub.append_of (.refl W) hW)⟩

/-- **A store inside `W`** keeps the state inside the call. -/
theorem store (h : InCallWR f W s₀ s) {m : Mem} {t : Ty} {q : Ptr} {v : Val} {a : Nat}
    (hst : s.mem.store t (.val q) v a = .ok m)
    (hW : WSet.Sub [(q.blk, q.off.toNat, t.storeSize)] W) : InCallWR f W s₀ (s.setMem m) :=
  h.setMem (Mem.writesOnly_store hst) hW (Mem.store_meta hst).2

/-- **A change of the top activation alone keeps the state inside the call**: the memory, the
active functions, the root flag and the next id as they were, the activations below the top one
(the caller's) too. The one proof behind the noted and marked writes. -/
theorem of_acts_tail (h : InCallWR f W s₀ s) {t : St} (hm : t.mem = s.mem)
    (ha : t.active = s.active) (ht : t.tagged = s.tagged) (hn : t.nextAct = s.nextAct)
    (hacts : t.acts.tail = s.acts.tail) (he : t.addrs.errno = s.addrs.errno := by first | rfl |
        simp) :
    InCallWR f W s₀ t :=
  ⟨⟨⟨hm ▸ h.frames, hacts.trans h.acts, ha ▸ h.active, ht ▸ h.tagged, hm ▸ h.usedAt,
    he.trans h.errno⟩, ha ▸ h.top,
    hn ▸ h.nextAct⟩,
    hm ▸ h.cells⟩

/-- A noted write changes only the activations. -/
private theorem noteWriteVia_fields (s : St) (ρ : Env) (lvl n : Nat) :
    (s.noteWriteVia ρ lvl n).mem = s.mem ∧ (s.noteWriteVia ρ lvl n).active = s.active ∧
      (s.noteWriteVia ρ lvl n).tagged = s.tagged ∧
      (s.noteWriteVia ρ lvl n).nextAct = s.nextAct := by
  unfold StG.noteWriteVia StG.noteWriteAt
  split
  · split <;> exact ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩

/-- A marked write changes only the activations. -/
private theorem markWriteVia_fields (s : St) (ρ : Env) (lvl n : Nat) :
    (s.markWriteVia ρ lvl n).mem = s.mem ∧ (s.markWriteVia ρ lvl n).active = s.active ∧
      (s.markWriteVia ρ lvl n).tagged = s.tagged ∧
      (s.markWriteVia ρ lvl n).nextAct = s.nextAct := by
  unfold StG.markWriteVia StG.markWriteAt
  split
  · split <;> exact ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩

/-- **A noted write** (a store through a `writeonly` parameter, `StG.noteWriteVia`) keeps the state
inside the call: it changes only the activations' records of written bytes, and the caller's
activations, which track no write (`StG.untaggedFree`), stay as they are. Under a caller that
restricts, `InCallWR.noteWriteViaR`. -/
theorem noteWriteVia (h : InCallWR f W s₀ s) (hu : s₀.untaggedFree = true) (ρ : Env)
    (lvl n : Nat) : InCallWR f W s₀ (s.noteWriteVia ρ lvl n) := by
  have hacts : (s.noteWriteVia ρ lvl n).acts.tail = s.acts.tail := by
    rw [h.acts]
    unfold StG.noteWriteVia
    split
    · rename_i q _
      unfold StG.noteWriteAt
      split
      · rename_i k _
        have e : ∀ (L : List Act) (g : Act → Act), (L.map g).tail = L.tail.map g := fun L g => by
          cases L <;> rfl
        simp only [St.acts_setActs]
        rw [e, h.acts]
        exact (List.map_congr_left fun a' ha' => Act.noteWrite_of_not_tracks (by
          have := List.all_eq_true.mp hu a' ha'
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
          exact this.1.2) _ _ _ _ _).trans (List.map_id _)
      · exact h.acts
    · exact h.acts
  obtain ⟨hm, ha, ht, hn⟩ := noteWriteVia_fields s ρ lvl n
  exact h.of_acts_tail hm ha ht hn hacts

/-- **A noted write under any caller** (`InCallWR.noteWriteVia` without `StG.untaggedFree`): a store
through a `writeonly` parameter's pointer whose outer activations let the write pass (`ArgNoteR`)
changes only the top activation's record of written bytes (`St.noteWriteVia_rest`), so the
caller's activations are kept: `copy` under an `-O1` caller. -/
theorem noteWriteViaR (h : InCallWR f W s₀ s) {i : Nat} {p : Ptr} (hn : ArgNoteR i p s) {ρ : Env}
    {lvl : Nat} {q : Ptr} (hρ : ρ[lvl]? = some (.ptr (.val q))) (hb : q.blk = p.blk) (n : Nat) :
    InCallWR f W s₀ (s.noteWriteVia ρ lvl n) := by
  obtain ⟨-, a, rest, -, T, hs, -, -, -, -, -, hr⟩ := hn
  have hr' : (s.setActs rest).passesPtr { q with tags := T } true = true := by
    rw [St.passesPtr_of_blk_tags _ (q' := { q with tags := T }) (q := { p with tags := T }) hb rfl]
    exact hr
  obtain ⟨w', hw'⟩ := St.noteWriteVia_rest hs hρ hr' n
  obtain ⟨hm, ha, ht, hnx⟩ := noteWriteVia_fields s ρ lvl n
  exact h.of_acts_tail hm ha ht hnx (by rw [hw', hs]; rfl)

/-- **A marked write under any caller** (a store through an `initializes` out-parameter's pointer,
`StG.markWriteVia`, its outer activations letting the write pass: `ArgMark`) keeps the state inside
the call: it changes only the top activation (its shadow's marks and its record of written bytes,
`St.markWriteVia_rest`). With `InCallWR.store`, the store itself; `setpt`/`mkpt` under an `-O1`
caller. -/
theorem markWriteVia (h : InCallWR f W s₀ s) {i : Nat} {p : Ptr} (hk : ArgMark i p s) {ρ : Env}
    {lvl : Nat} {q : Ptr} (hρ : ρ[lvl]? = some (.ptr (.val q))) (hq : q.tags = p.tags)
    (hb : q.blk = p.blk) (n : Nat) : InCallWR f W s₀ (s.markWriteVia ρ lvl n) := by
  obtain ⟨-, a, rest, keep, T, hs, hp, -, -, hid, -, hr⟩ := hk
  have hr' : (s.setActs rest).passesPtr { q with tags := T } true = true := by
    rw [St.passesPtr_of_blk_tags _ (q' := { q with tags := T }) (q := { p with tags := T }) hb rfl]
    exact hr
  obtain ⟨a', ha', -⟩ := St.markWriteVia_rest hs hρ (hq.trans hp) hid hr' n
  obtain ⟨hm, ha, ht, hnx⟩ := markWriteVia_fields s ρ lvl n
  exact h.of_acts_tail hm ha ht hnx (by rw [ha', hs]; rfl)

/-- A call inside the call that writes only inside `W'` (with `W'` in `W`) keeps the state inside
the call. -/
theorem writesOnlyR (h : InCallWR f W s₀ s) {W' : WSet} {s' : St} (hk : St.WritesOnlyR W' s s')
    (hW : W'.Sub W) : InCallWR f W s₀ s' :=
  ⟨h.toInCallR.kept hk.stack, (h.cells.trans hk.cells).mono (WSet.Sub.append_of (.refl W) hW)⟩

/-- **The `ret` of a call that wrote only inside `W`**: popping a frame that owns no block gives
the caller its stack back, its memory changed only inside `W` (`St.WritesOnlyR W`). -/
theorem exit (h : InCallWR f W s₀ s) {m : Mem} (ht : TopFrameEmpty s.mem)
    (hp : s.mem.popFrame = .ok m) :
    St.WritesOnlyR W s₀
      (((s.setMem m).setActive (s.setMem m).active.tail).setActs (s.setMem m).acts.tail) := by
  obtain ⟨hb, hc⟩ := popFrame_of_empty ht hp
  exact ⟨h.cells.congr_right hb hc, h.toInCallR.exit hp⟩

end InCallWR

/-- **A `ptrtoint` writes nothing** (`StG.expose`: it marks the pointer's block escaped, the flag
`Mem.WritesOnly` lets grow, and records what the environment may hold, `St.envHeld`), for every
write set: as a whole call, and inside a writing call (`InCallW.expose`, `InCallWR.expose`). Clang
`-O1` emits it for a pointer difference (`e - b`). The escape matters only to later external calls
(`Mem.envEscape`, `Mem.envApply`). -/
theorem St.writesOnlyR_expose (s : St) (q : Ptr) (W : WSet := []) :
    St.WritesOnlyR W s (s.expose q) :=
  ⟨Mem.writesOnly_escape s.mem q.blk W,
    ⟨⟨(Mem.escExt_escape s.mem q.blk).frames, rfl, rfl, id, rfl, rfl⟩, Nat.le_refl _⟩⟩

theorem InCallW.expose {W : WSet} {s₀ s : St} (h : InCallW W s₀ s) (q : Ptr) :
    InCallW W s₀ (s.expose q) :=
  h.writesOnly (St.writesOnlyR_expose s q).toWritesOnly (WSet.Sub.nil W)

theorem InCallWR.expose {f : FnId} {W : WSet} {s₀ s : St} (h : InCallWR f W s₀ s) (q : Ptr) :
    InCallWR f W s₀ (s.expose q) :=
  h.writesOnlyR (St.writesOnlyR_expose s q) (WSet.Sub.nil W)

/-- **A reader's body before its escape is inside a writing call of every write set**: from
`InCallKept` (the caller's blocks and contents as they were), `InCallWR f W` for any `W`, so a
reader that escapes a caller block (`ptrtoint`: `InCallWR.expose`) continues with `InCallWR f []`
and exits with `St.WritesOnlyR []`, the relation of readers that escape (`St.KeptR` excludes them:
its blocks are equal, the escape flag included). -/
theorem InCallKept.inCallWR {f : FnId} {s₀ s : St} (h : InCallKept f s₀ s) (W : WSet := []) :
    InCallWR f W s₀ s :=
  InCallWR.enter h.inCall h.blocks h.contents W

/-- **A rooted contract with a modifies clause as a call-site spec**: `spec_of_contract_writes_total`
with `St.WritesOnlyR`. -/
theorem spec_of_contract_writesR_total {α : Type} {x : M α} {P : SemM.Assn St Event} {R : α}
    {W : WSet} {Post : St → Prop}
    (h : ∀ s₀, Triple x (fun o s h => s = s₀ ∧ P o s h)
      (fun r _ s _ => r = R ∧ St.WritesOnlyR W s₀ s ∧ Post s) ((fun _ _ _ => False), DivPost.total))
    (Q : α → SemM.Assn St Event) (EU : Outcome → St → List Event → Prop) :
    Triple x (P ⊓ fun o s _ => ∀ s' h', St.WritesOnlyR W s s' → Post s' → Q R o s' h') Q
      (EU, DivPost.total) :=
  ⟨fun o s hist hp => by
    simp only [meet_apply_3] at hp
    exact (spec_of_contract_rel_total (Rel := fun s₀ s => St.WritesOnlyR W s₀ s ∧ Post s) h Q
      EU).le_wp o s hist (by simp only [meet_apply_3]; exact ⟨hp.1, fun s' h' hr => hp.2 s' h' hr.1 hr.2⟩)⟩

end LLVM2Lean.IR
