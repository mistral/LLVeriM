import LLVM2Lean.IR.Memory.Laws

/-!
# Address spaces in the memory: casts and their laws

(docs: modules and global values, "addrspacecast and accesses through a space")

The address-space layer over the memory, as data in the one `Mem`: every block records its home
space (`Fixed.space`), an access carries the static space of its pointer (`AccSpace`, `Mem.loadVia`,
`Mem.storeVia`, in `Memory/Mem.lean`), and `addrspacecast` is `Mem.castAS` here. The rules are the
fixed ones of `IR/Target.lean`, which are the table's on every supported target
(`Target.reaches_eq`).

The laws:
* `castAS_poison`: a cast of poison is poison (`LangRef c46feed:13757-13758`);
* `castAS_reach`: a cast into a space that reaches the block keeps the block, the offset and the
  roots ("if the address space conversion produces a dereferenceable result then both result and
  operand refer to the same memory location", `LangRef c46feed:13752-13754`);
* `castAS_unreach`: into a space that does not reach it, poison ("Unsupported address space casts
  return poison", `LangRef c46feed:13766-13767`), which the cast step never gives: it answers
  `unsupported` first (`castASRefused`);
* `loadVia_reach`, `storeVia_reach`: an access through a space that reaches the block, outside the
  `!noalias.addrspace` ranges, is the core access. With `loadVia_home` it is the licence
  `InferAddressSpaces` uses to move an access from the generic space to the object's own
  (`LangRef c46feed:4883-4885`);
* `loadVia_unreach`, `storeVia_unreach`: through a space that does not reach it, UB;
* `loadVia_null`, `storeVia_null`: through a space other than 0, the null pointer is
  `unsupported` (an object may sit at address 0 there, `IR/Target.lean`);
* `storeVia_readOnly`: a store into a read-only block is UB (a global of a read-only space is
  allocated read-only, `Mem.allocGlobal`);
* `space_store`, `space_storeVia`: stores leave every block's home space alone.

**The x86-64 collapse** (`x86_loadVia`, `x86_storeVia`): x86-64 supports space 0 only, so every
access of a well-formed x86-64 module goes through space 0 and it has no `addrspacecast`
(`Module.x86_access`, `Module.x86_cast`, `IR/Syntax/Sound.lean`, from the checker's
`Module.spacesOk`); through space 0 without `!noalias.addrspace`, `loadVia`/`storeVia` are
`load`/`store` (`loadVia_generic`, `storeVia_generic`, by `rfl`). Every proof about today's
accesses is a proof about the x86-64 instance.
-/

namespace LLVM2Lean.IR
open FVM

namespace Mem

/-! ## `addrspacecast` -/

/-- **`addrspacecast` to space `dst`** (`LangRef c46feed:13726-13771`). A pointer into a block that
`dst` reaches (`AddrSpace.reaches`) keeps its block, offset and roots: the result refers to the
same location. Every other value is poison:
* a block `dst` does not reach: the target does not support that cast;
* the null pointer of space 0, which designates no object: were the result dereferenceable, it
  would refer to the operand's location (`LangRef c46feed:13752-13754`), and it need not be the
  destination's null value (LLVM does not fold such casts). The null pointer of another space may
  designate an object (`IR/Target.lean`); `castVal` answers `unsupported` for its cast before
  `castAS` sees it, unless the cast is `nonnull`, which makes it poison (`castNonnull`);
* an address without provenance: the conversion of an address is the target's (an aperture
  added or removed), which the semantics does not model.

Each of these results is the target's, which LangRef does not fix, so the cast answers
`unsupported` there (`castASRefused`, the test the cast step makes, `PPtr.castR`) and `castAS`'s
poison is never observed. The source space is not read: a pointer of static space `s` points into
a block `s` reaches, so the block's home decides the cast. -/
def castAS (m : Mem) (dst : AddrSpace) : PPtr → PPtr
  | .val q =>
    match m.meta? q.blk with
    | some k => if q.blk ≠ 0 ∧ AddrSpace.reaches dst k.space then .val q else .poison
    | none => .poison
  | _ => .poison

/-- **`addrspacecast` from the fixed fields** `k?` of the pointer's block (`fixedP`, as the heap's
record request `fixedOf` answers them): `castAS` (`castASF_fixedP`). -/
def castASF (k? : Option Fixed) (dst : AddrSpace) : PPtr → PPtr
  | .val q =>
    match k? with
    | some k => if q.blk ≠ 0 ∧ AddrSpace.reaches dst k.space then .val q else .poison
    | none => .poison
  | _ => .poison

/-- **The casts whose result is the target's** (`castAS`'s poison cases but poison itself), which
the cast step answers `unsupported` (`PPtr.castR`): LangRef fixes the result only when it is
dereferenceable ("then both result and operand refer to the same memory location",
`LangRef c46feed:13752-13754`), and poison is its answer only for a pair of spaces the target does
not support ("Unsupported address space casts return poison", `:13766-13767`), which the semantics
does not tell apart from a supported pair whose result is not dereferenceable:
* a pointer into a block that `dst` does not reach, or a block that does not exist;
* the null pointer of space 0, which designates no object;
* an address without provenance, whose conversion (an aperture added or removed) is the target's.
`k?` is the fixed fields of the pointer's block (`fixedP`). -/
def castASRefusedF (k? : Option Fixed) (dst : AddrSpace) : PPtr → Bool
  | .val q =>
    match k? with
    | some k => q.blk = 0 || !AddrSpace.reaches dst k.space
    | none => true
  | .noprov _ .. => true
  | .poison => false

/-- `castASRefusedF` from the memory. -/
def castASRefused (m : Mem) (dst : AddrSpace) (p : PPtr) : Bool := castASRefusedF (m.fixedP p) dst p

/-- **A cast the step accepts is `castAS`'s value**: poison only for a poison operand. -/
theorem castAS_of_not_refused {m : Mem} {dst : AddrSpace} {p : PPtr}
    (h : m.castASRefused dst p = false) (hp : p ≠ .poison) : ∃ q, p = .val q ∧ m.castAS dst p = p := by
  cases p with
  | poison => exact absurd rfl hp
  | noprov => simp [castASRefused, castASRefusedF] at h
  | val q =>
    refine ⟨q, rfl, ?_⟩
    simp only [castASRefused, castASRefusedF, fixedP, fixedOf] at h
    simp only [castAS]
    cases hk : m.meta? q.blk with
    | none => simp [hk] at h
    | some k =>
      simp only [hk, Option.map_some, Bool.or_eq_false_iff, decide_eq_false_iff_not,
        Bool.not_eq_false'] at h
      simp [h.1, h.2]

@[simp] theorem castASF_fixedP (m : Mem) (dst : AddrSpace) (p : PPtr) :
    castASF (m.fixedP p) dst p = m.castAS dst p := by
  cases p with
  | val q =>
    simp only [castASF, castAS, fixedP, fixedOf]
    cases m.meta? q.blk <;> rfl
  | noprov a => rfl
  | poison => rfl

@[simp] theorem castAS_poison (m : Mem) (dst : AddrSpace) : m.castAS dst .poison = .poison := rfl

@[simp] theorem castAS_noprov (m : Mem) (dst : AddrSpace) (a : BitVec 64) :
    m.castAS dst (.noprov a) = .poison := rfl

theorem castAS_null (m : Mem) (dst : AddrSpace) {q : Ptr} (h : q.blk = 0) :
    m.castAS dst (.val q) = .poison := by
  simp only [castAS]; split <;> simp [h]

theorem castAS_reach {m : Mem} {dst : AddrSpace} {q : Ptr} {k : BlockMeta} (h0 : q.blk ≠ 0)
    (hk : m.meta? q.blk = some k) (hr : AddrSpace.reaches dst k.space = true) :
    m.castAS dst (.val q) = .val q := by
  simp [castAS, hk, h0, hr]

theorem castAS_unreach {m : Mem} {dst : AddrSpace} {q : Ptr} {k : BlockMeta}
    (hk : m.meta? q.blk = some k) (hr : AddrSpace.reaches dst k.space = false) :
    m.castAS dst (.val q) = .poison := by
  simp [castAS, hk, hr]

/-- A cast to space 0 keeps every pointer into an existing non-null block. -/
theorem castAS_generic {m : Mem} {q : Ptr} {k : BlockMeta} (h0 : q.blk ≠ 0)
    (hk : m.meta? q.blk = some k) : m.castAS 0 (.val q) = .val q :=
  castAS_reach h0 hk (AddrSpace.reaches_zero _)

/-- What a cast gives: poison, or the pointer itself, into a block the destination reaches. -/
theorem castAS_cases (m : Mem) (dst : AddrSpace) (p : PPtr) :
    m.castAS dst p = .poison ∨
      ∃ q k, p = .val q ∧ q.blk ≠ 0 ∧ m.meta? q.blk = some k ∧
        AddrSpace.reaches dst k.space = true ∧ m.castAS dst p = p := by
  cases p with
  | val q =>
    cases hk : m.meta? q.blk with
    | none => left; simp [castAS, hk]
    | some k =>
      by_cases h : q.blk ≠ 0 ∧ AddrSpace.reaches dst k.space = true
      · right; exact ⟨q, k, rfl, h.1, hk, h.2, castAS_reach h.1 hk h.2⟩
      · left; simp only [castAS, hk]
        rw [ite_eq_right_iff.mpr (fun h' => absurd h' (by simpa using h))]
  | noprov a => left; rfl
  | poison => left; rfl

/-! ## The address-space check -/

@[simp] theorem spaceCheck_generic (m : Mem) (p : PPtr) : m.spaceCheck {} p = .ok () := by
  unfold spaceCheck
  repeat' split
  all_goals simp_all [AccSpace.excludes, AddrSpace.reaches]

/-- The check passes for a non-null block the access's space reaches, outside the excluded
ranges. -/
theorem spaceCheck_reach {m : Mem} {sp : AccSpace} {q : Ptr} {k : BlockMeta} (h0 : q.blk ≠ 0)
    (hk : m.meta? q.blk = some k) (hr : AddrSpace.reaches sp.via k.space = true)
    (hx : sp.excludes k.space = false) : m.spaceCheck sp (.val q) = .ok () := by
  simp [spaceCheck, h0, hk, hr, hx]

/-- The check passes on the home space of a non-null block. -/
theorem spaceCheck_home {m : Mem} {q : Ptr} {k : BlockMeta} (h0 : q.blk ≠ 0)
    (hk : m.meta? q.blk = some k) : m.spaceCheck { via := k.space } (.val q) = .ok () :=
  spaceCheck_reach h0 hk (AddrSpace.reaches_self _) (by simp [AccSpace.excludes])

theorem spaceCheck_unreach {m : Mem} {sp : AccSpace} {q : Ptr} {k : BlockMeta} (h0 : q.blk ≠ 0)
    (hk : m.meta? q.blk = some k) (hr : AddrSpace.reaches sp.via k.space = false) :
    ∃ msg, m.spaceCheck sp (.val q) = .error (.ub msg) := by
  simp [spaceCheck, hk, hr, h0, ub]

/-- **The null pointer through a space other than 0 is `unsupported`**: an object may sit at
address 0 of that space (`LangRef c46feed:4876-4878`), which the null block cannot model. -/
theorem spaceCheck_null {m : Mem} {sp : AccSpace} {q : Ptr} (h0 : q.blk = 0) (hv : sp.via ≠ 0) :
    ∃ msg, m.spaceCheck sp (.val q) = .error (.unsupported msg) := by
  simp [spaceCheck, h0, hv]

/-- The check fails only with UB, or `unsupported` (the null pointer of a space other than 0). -/
theorem spaceCheck_error {m : Mem} {sp : AccSpace} {p : PPtr} {e : Outcome}
    (h : m.spaceCheck sp p = .error e) : (∃ msg, e = .ub msg) ∨ ∃ msg, e = .unsupported msg := by
  unfold spaceCheck ub at h
  repeat' split at h
  all_goals first
    | exact .inl ⟨_, (Except.error.inj h).symm⟩
    | exact .inr ⟨_, (Except.error.inj h).symm⟩
    | cases h

/-- Off the null block the check fails only with UB. -/
theorem spaceCheck_error_ub {m : Mem} {sp : AccSpace} {q : Ptr} {e : Outcome} (h0 : q.blk ≠ 0)
    (h : m.spaceCheck sp (.val q) = .error e) : ∃ msg, e = .ub msg := by
  unfold spaceCheck ub at h
  simp only [h0, ↓reduceIte] at h
  repeat' split at h
  all_goals first | exact ⟨_, (Except.error.inj h).symm⟩ | cases h

/-- `spaceCheck` reads only the metadata of the block. -/
theorem spaceCheck_congr {m m' : Mem} {sp : AccSpace} {q : Ptr}
    (h : m'.meta? q.blk = m.meta? q.blk) :
    m'.spaceCheck sp (.val q) = m.spaceCheck sp (.val q) := by
  simp only [spaceCheck, h]

/-! ## Accesses through a space -/

/-- **The generic access is the core access** (the collapse at space 0, by definition). -/
@[simp] theorem loadVia_generic (m : Mem) (t : Ty) (p : PPtr) (a : Nat) :
    m.loadVia {} t p a = m.load t p a := rfl

@[simp] theorem storeVia_generic (m : Mem) (t : Ty) (p : PPtr) (v : Val) (a : Nat) :
    m.storeVia {} t p v a = m.store t p v a := rfl

/-- `loadVia` is the check, then the core load, at every space. -/
theorem loadVia_eq (m : Mem) (sp : AccSpace) (t : Ty) (p : PPtr) (a : Nat) :
    m.loadVia sp t p a = (do m.spaceCheck sp p; m.load t p a) := by
  unfold loadVia; split
  · rw [spaceCheck_generic]; rfl
  · rfl

theorem storeVia_eq (m : Mem) (sp : AccSpace) (t : Ty) (p : PPtr) (v : Val) (a : Nat) :
    m.storeVia sp t p v a = (do m.spaceCheck sp p; m.store t p v a) := by
  unfold storeVia; split
  · rw [spaceCheck_generic]; rfl
  · rfl

/-- A load through a space either fails or gives what the core load gives. -/
theorem loadVia_ok {m : Mem} {sp : AccSpace} {t : Ty} {p : PPtr} {a : Nat} {v : Val}
    (h : m.loadVia sp t p a = .ok v) : m.load t p a = .ok v := by
  rw [loadVia_eq] at h
  cases hc : m.spaceCheck sp p with
  | error e => simp [hc, bind, Except.bind] at h
  | ok u => simpa [hc, bind, Except.bind] using h

theorem storeVia_ok {m m' : Mem} {sp : AccSpace} {t : Ty} {p : PPtr} {v : Val} {a : Nat}
    (h : m.storeVia sp t p v a = .ok m') : m.store t p v a = .ok m' := by
  rw [storeVia_eq] at h
  cases hc : m.spaceCheck sp p with
  | error e => simp [hc, bind, Except.bind] at h
  | ok u => simpa [hc, bind, Except.bind] using h

/-- **`loadVia_reach`**: through a space that reaches the (non-null) block, outside the excluded
ranges, the access is the core load. -/
theorem loadVia_reach {m : Mem} {sp : AccSpace} {t : Ty} {q : Ptr} {a : Nat} {k : BlockMeta}
    (h0 : q.blk ≠ 0) (hk : m.meta? q.blk = some k) (hr : AddrSpace.reaches sp.via k.space = true)
    (hx : sp.excludes k.space = false) : m.loadVia sp t (.val q) a = m.load t (.val q) a := by
  rw [loadVia_eq, spaceCheck_reach h0 hk hr hx]; rfl

theorem storeVia_reach {m : Mem} {sp : AccSpace} {t : Ty} {q : Ptr} {v : Val} {a : Nat}
    {k : BlockMeta} (h0 : q.blk ≠ 0) (hk : m.meta? q.blk = some k)
    (hr : AddrSpace.reaches sp.via k.space = true) (hx : sp.excludes k.space = false) :
    m.storeVia sp t (.val q) v a = m.store t (.val q) v a := by
  rw [storeVia_eq, spaceCheck_reach h0 hk hr hx]; rfl

/-- **The `InferAddressSpaces` licence**: an access through the block's own space is the generic
access (`LangRef c46feed:4883-4885`: "If an object can be proven accessible through a pointer with
a different address space, the access may be modified to use that address space"). The null
block is no object, and the licence does not hold for it: through space 0 its access is UB,
through another `unsupported` (`loadVia_null`). -/
theorem loadVia_home {m : Mem} {t : Ty} {q : Ptr} {a : Nat} {k : BlockMeta} (h0 : q.blk ≠ 0)
    (hk : m.meta? q.blk = some k) :
    m.loadVia { via := k.space } t (.val q) a = m.loadVia {} t (.val q) a := by
  rw [loadVia_eq, spaceCheck_home h0 hk]; rfl

theorem storeVia_home {m : Mem} {t : Ty} {q : Ptr} {v : Val} {a : Nat} {k : BlockMeta}
    (h0 : q.blk ≠ 0) (hk : m.meta? q.blk = some k) :
    m.storeVia { via := k.space } t (.val q) v a = m.storeVia {} t (.val q) v a := by
  rw [storeVia_eq, spaceCheck_home h0 hk]; rfl

/-- **`loadVia_null`**: through a space other than 0, an access to the null pointer is
`unsupported` (`spaceCheck_null`). -/
theorem loadVia_null {m : Mem} {sp : AccSpace} {t : Ty} {q : Ptr} {a : Nat} (h0 : q.blk = 0)
    (hv : sp.via ≠ 0) : ∃ msg, m.loadVia sp t (.val q) a = .error (.unsupported msg) := by
  obtain ⟨msg, hm⟩ := spaceCheck_null (m := m) h0 hv
  exact ⟨msg, by rw [loadVia_eq, hm]; rfl⟩

theorem storeVia_null {m : Mem} {sp : AccSpace} {t : Ty} {q : Ptr} {v : Val} {a : Nat}
    (h0 : q.blk = 0) (hv : sp.via ≠ 0) :
    ∃ msg, m.storeVia sp t (.val q) v a = .error (.unsupported msg) := by
  obtain ⟨msg, hm⟩ := spaceCheck_null (m := m) h0 hv
  exact ⟨msg, by rw [storeVia_eq, hm]; rfl⟩

/-- **`loadVia_unreach`**: through a space that does not reach the block, UB. -/
theorem loadVia_unreach {m : Mem} {sp : AccSpace} {t : Ty} {q : Ptr} {a : Nat} {k : BlockMeta}
    (h0 : q.blk ≠ 0) (hk : m.meta? q.blk = some k)
    (hr : AddrSpace.reaches sp.via k.space = false) :
    ∃ msg, m.loadVia sp t (.val q) a = .error (.ub msg) := by
  obtain ⟨msg, hm⟩ := spaceCheck_unreach (sp := sp) h0 hk hr
  exact ⟨msg, by rw [loadVia_eq, hm]; rfl⟩

theorem storeVia_unreach {m : Mem} {sp : AccSpace} {t : Ty} {q : Ptr} {v : Val} {a : Nat}
    {k : BlockMeta} (h0 : q.blk ≠ 0) (hk : m.meta? q.blk = some k)
    (hr : AddrSpace.reaches sp.via k.space = false) :
    ∃ msg, m.storeVia sp t (.val q) v a = .error (.ub msg) := by
  obtain ⟨msg, hm⟩ := spaceCheck_unreach (sp := sp) h0 hk hr
  exact ⟨msg, by rw [storeVia_eq, hm]; rfl⟩

/-- **A store into a read-only block is UB**, through any space, for a value its type admits, of a
type with a byte to store (a zero-size store there is UB too for a constant, `Mem.zeroUB`, and
`unsupported` for a code block, `Mem.zeroSizeAccess`). The
block is not the null one, which is read-only but no object (`storeVia_null`). -/
theorem storeVia_readOnly {m : Mem} {sp : AccSpace} {t : Ty} {q : Ptr} {v : Val} {a : Nat}
    {k : BlockMeta} (h0 : q.blk ≠ 0) (hk : m.meta? q.blk = some k) (hro : k.readOnly = true)
    (ht : t.storable = true) (hv : t.admits v = true) (hn : t.storeSize ≠ 0 := by decide) :
    ∃ msg, m.storeVia sp t (.val q) v a = .error (.ub msg) := by
  rw [storeVia_eq]
  cases hc : m.spaceCheck sp (.val q) with
  | error e => obtain ⟨msg, rfl⟩ := spaceCheck_error_ub h0 hc; exact ⟨msg, rfl⟩
  | ok u =>
    cases hk' : m.check q t.storeSize a .write with
    | error e =>
      rcases check_error_ub_or hk' with ⟨msg, rfl⟩ | ⟨hr, -⟩ | ⟨hr, -⟩ | ⟨hn0, -⟩
      · exact ⟨msg, by simp only [bind, Except.bind]; exact store_eq_ub ht hv hk'⟩
      · cases hr
      · cases hr
      · exact absurd hn0 hn
    | ok k' =>
      obtain ⟨-, h1, -, -, h4, -⟩ := check_eq_ok_iff.mp hk'
      rw [hk] at h1; cases h1
      rw [(h4 rfl).2] at hro; cases hro

/-- **The home space is invariant under stores**: a store changes no block record. -/
theorem space_store {m m' : Mem} {t : Ty} {p : PPtr} {v : Val} {a : Nat}
    (h : m.store t p v a = .ok m') (b : BlockId) :
    (m'.meta? b).map (·.space) = (m.meta? b).map (·.space) := by
  simp [meta?, (store_meta h).1]

theorem space_storeVia {m m' : Mem} {sp : AccSpace} {t : Ty} {p : PPtr} {v : Val} {a : Nat}
    (h : m.storeVia sp t p v a = .ok m') (b : BlockId) :
    (m'.meta? b).map (·.space) = (m.meta? b).map (·.space) :=
  space_store (storeVia_ok h) b

/-! ## The load the semantics runs, through a space (`loadViaU`) -/

@[simp] theorem loadViaU_generic (m : Mem) (t : Ty) (p : PPtr) (a : Nat) :
    m.loadViaU {} t p a = m.loadU t p a := rfl

/-- `loadViaU` is the check, then the core load with its refusal, at every space. -/
theorem loadViaU_eq (m : Mem) (sp : AccSpace) (t : Ty) (p : PPtr) (a : Nat) :
    m.loadViaU sp t p a = (do m.spaceCheck sp p; m.loadU t p a) := by
  unfold loadViaU; split
  · rw [spaceCheck_generic]; rfl
  · rfl

/-- A load through a space, with its refusal, either fails or gives what `loadU` gives. -/
theorem loadViaU_ok {m : Mem} {sp : AccSpace} {t : Ty} {p : PPtr} {a : Nat} {v : Val}
    (h : m.loadViaU sp t p a = .ok v) : m.loadU t p a = .ok v := by
  rw [loadViaU_eq] at h
  cases hc : m.spaceCheck sp p with
  | error e => simp [hc, bind, Except.bind] at h
  | ok u => simpa [hc, bind, Except.bind] using h

/-- **`loadViaU` is `loadVia` or its refusal** (`loadU_cases`). -/
theorem loadViaU_cases (m : Mem) (sp : AccSpace) (t : Ty) (p : PPtr) (a : Nat) :
    m.loadViaU sp t p a = m.loadVia sp t p a ∨
      ((m.loadViaU sp t p a = .error unspecRead ∨ m.loadViaU sp t p a = .error addrRead) ∧
        ∃ v, m.loadVia sp t p a = .ok v) := by
  rw [loadViaU_eq, loadVia_eq]
  cases hc : m.spaceCheck sp p with
  | error e => exact Or.inl rfl
  | ok u =>
    simp only [bind, Except.bind]
    exact loadU_cases m t p a

/-- Where `loadViaU` succeeds, `loadVia` gives the same value. -/
theorem loadVia_of_loadViaU {m : Mem} {sp : AccSpace} {t : Ty} {p : PPtr} {a : Nat} {v : Val}
    (h : m.loadViaU sp t p a = .ok v) : m.loadVia sp t p a = .ok v := by
  rcases loadViaU_cases m sp t p a with e | ⟨he | he, -⟩
  · rw [← e]; exact h
  · rw [he] at h; cases h
  · rw [he] at h; cases h

/-- `loadVia`'s errors are `loadViaU`'s: the decided UB comes before the refusal. -/
theorem loadViaU_error_of_loadVia {m : Mem} {sp : AccSpace} {t : Ty} {p : PPtr} {a : Nat}
    {e : Outcome} (h : m.loadVia sp t p a = .error e) : m.loadViaU sp t p a = .error e := by
  rcases loadViaU_cases m sp t p a with e' | ⟨-, v, hv⟩
  · rw [e']; exact h
  · rw [hv] at h; cases h

theorem loadViaU_reach {m : Mem} {sp : AccSpace} {t : Ty} {q : Ptr} {a : Nat} {k : BlockMeta}
    (h0 : q.blk ≠ 0) (hk : m.meta? q.blk = some k) (hr : AddrSpace.reaches sp.via k.space = true)
    (hx : sp.excludes k.space = false) : m.loadViaU sp t (.val q) a = m.loadU t (.val q) a := by
  rw [loadViaU_eq, spaceCheck_reach h0 hk hr hx]; rfl

theorem loadViaU_home {m : Mem} {t : Ty} {q : Ptr} {a : Nat} {k : BlockMeta} (h0 : q.blk ≠ 0)
    (hk : m.meta? q.blk = some k) :
    m.loadViaU { via := k.space } t (.val q) a = m.loadViaU {} t (.val q) a := by
  rw [loadViaU_eq, spaceCheck_home h0 hk]; rfl

theorem loadViaU_null {m : Mem} {sp : AccSpace} {t : Ty} {q : Ptr} {a : Nat} (h0 : q.blk = 0)
    (hv : sp.via ≠ 0) : ∃ msg, m.loadViaU sp t (.val q) a = .error (.unsupported msg) := by
  obtain ⟨msg, hm⟩ := spaceCheck_null (m := m) h0 hv
  exact ⟨msg, by rw [loadViaU_eq, hm]; rfl⟩

theorem loadViaU_unreach {m : Mem} {sp : AccSpace} {t : Ty} {q : Ptr} {a : Nat} {k : BlockMeta}
    (h0 : q.blk ≠ 0) (hk : m.meta? q.blk = some k)
    (hr : AddrSpace.reaches sp.via k.space = false) :
    ∃ msg, m.loadViaU sp t (.val q) a = .error (.ub msg) := by
  obtain ⟨msg, hm⟩ := spaceCheck_unreach (sp := sp) h0 hk hr
  exact ⟨msg, by rw [loadViaU_eq, hm]; rfl⟩

/-! ## The x86-64 collapse -/

/-- **On x86-64 every access is the core access**: its one space is 0 (`Module.x86_access` derives
the hypothesis from a well-formed module whose target is x86-64), and without
`!noalias.addrspace` (whose ranges LLVM allows on any target, and which the check then reads) the
access is `load` itself. -/
theorem x86_loadVia {sp : AccSpace} (hs : Target.x86.supports sp.via = true) (hn : sp.noalias = [])
    (m : Mem) (t : Ty) (p : PPtr) (a : Nat) : m.loadVia sp t p a = m.load t p a := by
  obtain ⟨via, ns⟩ := sp
  simp only [Target.x86_supports, beq_iff_eq] at hs
  simp only at hn
  subst hs hn; rfl

theorem x86_loadViaU {sp : AccSpace} (hs : Target.x86.supports sp.via = true)
    (hn : sp.noalias = []) (m : Mem) (t : Ty) (p : PPtr) (a : Nat) :
    m.loadViaU sp t p a = m.loadU t p a := by
  obtain ⟨via, ns⟩ := sp
  simp only [Target.x86_supports, beq_iff_eq] at hs
  simp only at hn
  subst hs hn; rfl

theorem x86_storeVia {sp : AccSpace} (hs : Target.x86.supports sp.via = true)
    (hn : sp.noalias = []) (m : Mem) (t : Ty) (p : PPtr) (v : Val) (a : Nat) :
    m.storeVia sp t p v a = m.store t p v a := by
  obtain ⟨via, ns⟩ := sp
  simp only [Target.x86_supports, beq_iff_eq] at hs
  simp only at hn
  subst hs hn; rfl

end Mem

end LLVM2Lean.IR
