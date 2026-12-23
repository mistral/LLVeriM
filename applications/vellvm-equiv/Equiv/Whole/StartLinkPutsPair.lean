import Equiv.Whole.StartLinkLoadStorePair
import LLVM2Lean.IR.Sem.Exec

/-!
# `puts`: the C-string read under the address-free `MemRen` (option (4))

The part of the `.env` arm's `puts` case that sees only memories. The
arm (`EnvCase (QFn .puts)`, StartLinkStepEnv) becomes a thin wrapper once `StRen`/`Rel` (part (ii))
are restated. This is the same split as StartLinkIntrPair and StartLinkLoadStorePair.

`puts(q)` reads its string by `Mem.readCStr (.val q) none` (LLVM2Lean `IR/Memory/CStr.lean`). It does
`hiddenAt`, then `check q 1 1 .read`, then a dead-block test, and then one `i8` `loadU` per byte at
`q.off + i` (64-bit wrapping), for `i < size + 1`. On a poison byte it reads `Mem.uninitAt`, the
`contents` key, for its UB message.

* `readCStr_go_pair`, `readCStr_pair`: the linked read at the renamed pointer is the unlinked read
  (the bytes are data, so `renVal` keeps them; the errors are equal). Premise: `ByteReadOk ... q' 1`
  (StartLinkLoadStorePair, the shared byte-read `Prop`) at **every cell the read loads**,
  `q' = {q with off := q.off + i}` for `i ≤ size` with every earlier cell a non-NUL data byte
  (`CStrCells`). Per cell, so the 64-bit wrap of the offset needs no side condition.
* `RdCStr`, `cstrCells_of_rd`: the read site for `puts` (`byteReadReach_stmt RdCStr`).
* `addrOf_isSome_pair`: the prelude's address test (`PPtr.addr?`, `checkArgs`) has the same verdict.
  The address itself differs, but only `isSome` is read on `puts`' path (no `nonnull`/`align`).

**Why the premise is needed**: without `NoFrag`, a stored pointer fragment
read as an `i8` resolves to its block's address, which differs between the two runs. For example,
store a pointer into an `i8` buffer and then `puts(buf)`: the two runs print different bytes. No
pointer is stored, so `frags` is discharged from `NoFragReach`.

No address is paired, and no new hypothesis is introduced; `ByteReadOk` is the existing hypothesis.
-/

namespace Equiv.Whole.StartLinkRen
open LLVM2Lean FVM LLVM2Lean.IR
set_option autoImplicit false

variable {ren : BlockId → BlockId} {δ : Nat} {extra : BlockId → Prop} {Z : List (BlockId × Nat)}
  {mU mL : Mem}

/-- The cell `i` of a C string at `q`: `readCStr.go`'s pointer `q'` (64-bit offset arithmetic). -/
def cstrCell (q : Ptr) (i : Nat) : Ptr := { q with off := q.off + BitVec.ofNat 64 i }

/-- Cell `j` of the string at `q` loads as a non-NUL data byte (unlinked): the read goes on past it. -/
def CStrMore (mU : Mem) (q : Ptr) (j : Nat) : Prop :=
  ∃ b : BitVec 8, mU.loadU (.int 8) (.val (cstrCell q j)) 1 = .ok (.int 8 (.val b)) ∧ b ≠ 0

/-- **The cells a `readCStr` at `q` loads** (unlinked run): cell `i ≤ size` of `q`'s block, when
every earlier cell loaded a non-NUL data byte (`CStrMore`), so the read reaches it. Each such
one-byte read is renaming-safe (`ByteReadOk`). Cells past the first NUL, poison or failed load are
not required. Vacuous when the block does not exist; then the read fails at `check` on both sides. -/
def CStrCells (ren : BlockId → BlockId) (Z : List (BlockId × Nat)) (mU mL : Mem) (q : Ptr) : Prop :=
  ∀ k, mU.meta? q.blk = some k → ∀ i ≤ k.size, (∀ j < i, CStrMore mU q j) →
    ByteReadOk ren Z mU mL (cstrCell q i) 1

theorem renPtr_cstrCell (q : Ptr) (i : Nat) :
    renPtr ren (cstrCell q i) = { renPtr ren q with off := (renPtr ren q).off + BitVec.ofNat 64 i } :=
  rfl

/-- `uninitAt` agrees on a cell `ByteReadOk` covers (`keys`, and the liveness by `AddrRel`). -/
theorem MemRen.uninitAt_pair (h : MemRen ren δ extra Z mU mL) {q : Ptr}
    (hb : ByteReadOk ren Z mU mL q 1) :
    mL.uninitAt (ren q.blk) q.off.toNat = mU.uninitAt q.blk q.off.toNat := by
  unfold Mem.uninitAt
  have hk := hb.keys 0 (by omega)
  simp only [Nat.add_zero] at hk
  rw [hk]
  rcases h.meta_rel q.blk with ⟨h1, h2⟩ | ⟨k, kL, h1, h2, hr⟩
  · rw [h1, h2]
  · rw [h1, h2]; simp [hr.live]

/-- **The string loop under the renaming**: equal results, given `ByteReadOk` at each cell it
loads (`i < left`, every earlier cell a non-NUL data byte). -/
theorem MemRen.readCStr_go_pair (h : MemRen ren δ extra Z mU mL) (q : Ptr) (left : Nat)
    (hB : ∀ i < left, (∀ j < i, CStrMore mU q j) → ByteReadOk ren Z mU mL (cstrCell q i) 1) :
    ∀ (fuel i : Nat) (acc : Array UInt8), (∀ j < i, CStrMore mU q j) →
      Mem.readCStr.go mL (renPtr ren q) left fuel i acc = Mem.readCStr.go mU q left fuel i acc
  | 0, _, _, _ => rfl
  | fuel + 1, i, acc, hP => by
    unfold Mem.readCStr.go
    by_cases hl : left ≤ i
    · rw [ite_eq_left hl, ite_eq_left hl]
    · rw [ite_eq_right hl, ite_eq_right hl]
      have hb := hB i (by omega) hP
      have hld : mL.loadU (.int 8) (.val ⟨(renPtr ren q).blk, (renPtr ren q).off + BitVec.ofNat 64 i,
            (renPtr ren q).tags⟩) 1 =
          renVal ren <$> mU.loadU (.int 8) (.val ⟨q.blk, q.off + BitVec.ofNat 64 i, q.tags⟩) 1 :=
        h.loadU_pair (.int 8) 1 hb
      have hun : mL.uninitAt (renPtr ren q).blk ((renPtr ren q).off + BitVec.ofNat 64 i).toNat =
          mU.uninitAt q.blk (q.off + BitVec.ofNat 64 i).toNat := h.uninitAt_pair hb
      have ih := h.readCStr_go_pair q left hB fuel (i + 1)
      dsimp only
      rw [hld, hun]
      cases hv : mU.loadU (.int 8) (.val ⟨q.blk, q.off + BitVec.ofNat 64 i, q.tags⟩) 1 with
      | error e => rfl
      | ok v =>
        simp only [Functor.map, Except.map, bind, Except.bind]
        cases v with
        | int w pv =>
          rw [renVal_int]
          split
          · rename_i b heq
            cases heq
            split
            · rfl
            · rename_i hb0
              refine ih _ (fun j hj => ?_)
              rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
              · exact hP j hj
              · exact ⟨b, hv, hb0⟩
          · rfl
        | ptr p => rw [renVal_ptr]
        | byte bs => rw [renVal_byte]
        | vec vs => rw [renVal_vec]
        | agg vs => rw [renVal_agg]
        | unit => rw [renVal_unit]

theorem AddrRel.hidden {k kL : BlockMeta} (h : AddrRel k kL) : kL.hidden = k.hidden := by
  have := congrArg BlockMeta.hidden h; exact this

/-- `hiddenAt` agrees under the renaming. -/
theorem MemRen.hiddenAt_pair (h : MemRen ren δ extra Z mU mL) (b : BlockId) :
    mL.hiddenAt (ren b) = mU.hiddenAt b := by
  unfold Mem.hiddenAt
  rcases h.meta_rel b with ⟨h1, h2⟩ | ⟨k, kL, h1, h2, hr⟩
  · rw [h1, h2]
  · rw [h1, h2]; simp [hr.hidden]

/-- The block size the read is bounded by agrees under the renaming. -/
theorem MemRen.size_pair (h : MemRen ren δ extra Z mU mL) (b : BlockId) :
    (mL.meta? (ren b)).map (·.size) = (mU.meta? b).map (·.size) := by
  rcases h.meta_rel b with ⟨h1, h2⟩ | ⟨k, kL, h1, h2, hr⟩
  · rw [h1, h2]
  · rw [h1, h2]; simp [hr.size]

/-- **`puts`' C-string read under the renaming**: the linked read at the renamed pointer is the
unlinked read, given `ByteReadOk` at every cell it may load (`CStrCells`). -/
theorem MemRen.readCStr_pair (h : MemRen ren δ extra Z mU mL) {q : Ptr}
    (hC : CStrCells ren Z mU mL q) :
    mL.readCStr (.val (renPtr ren q)) none = mU.readCStr (.val q) none := by
  have hre : ∀ k kL, mU.meta? q.blk = some k → mL.meta? (ren q.blk) = some kL →
      mL.reused kL = mU.reused k := fun k kL hk hkL => by
    have hb := hC k hk 0 (Nat.zero_le _) (fun _ h => absurd h (Nat.not_lt_zero _))
    exact hb.reuse k kL hk hkL
  have hc := h.check_rel q 1 1 .read hre
  have hhid := h.hiddenAt_pair q.blk
  have hsz := h.size_pair q.blk
  simp only [Mem.readCStr, Mem.deref, bind, Except.bind, renPtr_blk, hhid, hsz]
  split
  · rfl
  · revert hc
    cases hcU : mU.check q 1 1 .read with
    | error e =>
      cases mL.check (renPtr ren q) 1 1 .read with
      | error e' => intro hc; cases hc; rfl
      | ok _ => intro hc; cases hc
    | ok k =>
      cases mL.check (renPtr ren q) 1 1 .read with
      | error _ => intro hc; cases hc
      | ok kL =>
        intro hc
        dsimp only
        rw [show kL.live = k.live from AddrRel.live hc]
        split
        · rfl
        · have hk : mU.meta? q.blk = some k := check_ok_meta hcU
          rw [hk]
          exact h.readCStr_go_pair q _ (fun i hi => hC k hk i (by simp at hi; omega)) _ _ _
            (fun _ h => absurd h (Nat.not_lt_zero _))

/-- **The prelude's address test has the same verdict** (`PPtr.addr?` of `.val q` is `addrOf`):
the two addresses differ, but one exists exactly when the other does. -/
theorem MemRen.addrOf_isSome_pair (h : MemRen ren δ extra Z mU mL) (q : Ptr) :
    (mL.addrOf (renPtr ren q)).isSome = (mU.addrOf q).isSome := by
  unfold Mem.addrOf
  rw [renPtr_blk]
  rcases h.meta_rel q.blk with ⟨h1, h2⟩ | ⟨k, kL, h1, h2, _⟩
  · rw [h1, h2]; rfl
  · rw [h1, h2]; rfl

/-- `addrOf_isSome_pair`, in the form `puts_prelude` takes (`hp : addr? = some a`). -/
theorem MemRen.addrOf_some_pair (h : MemRen ren δ extra Z mU mL) {q : Ptr} {a : BitVec 64}
    (ha : mU.addrOf q = some a) : ∃ aL, mL.addrOf (renPtr ren q) = some aL := by
  have := h.addrOf_isSome_pair q
  rw [ha] at this
  exact Option.isSome_iff_exists.mp this

/-! ## The read site for P2 (`byteReadReach_stmt RdCStr`) -/

/-- **The `puts` read site** (`Rd` for `puts`): the reached unlinked
configuration runs a fresh `puts` environment frame (`QFn .puts`: not exiting, not started, its
declaration the `puts` built-in) whose argument is `.ptr (.val q)`. The selected one-byte reads are
the cells `readCStr` loads: `cstrCell q i` for `i ≤` the block's size, every earlier cell a non-NUL
data byte. `byteReadReach_stmt RdCStr` gives `CStrCells` at that state (`cstrCells_of_rd`). The
oracle argument is unused. -/
def RdCStr (m : Module) (_oU : Orc) (xU : MCfg) (q' : Ptr) (n : Nat) : Prop :=
  ∃ e st q dc k i, xU.1 = .exec (.env e) st ∧ e.exit = none ∧ e.started = false ∧
    m.decls[e.decl]? = some dc ∧ dc.builtin? = some .puts ∧ e.args = [.ptr (.val q)] ∧
    xU.2.mem.meta? q.blk = some k ∧ i ≤ k.size ∧ (∀ j < i, CStrMore xU.2.mem q j) ∧
    q' = cstrCell q i ∧ n = 1

/-- `CStrCells` from the per-cell reads `RdCStr` selects. -/
theorem cstrCells_of_rd {m : Module} {oU : Orc} {xU : MCfg} {mL : Mem} {e : EnvFrame}
    {st : List CallFrame} {q : Ptr} {dc : Decl} (hx : xU.1 = .exec (.env e) st)
    (hex : e.exit = none) (hst : e.started = false) (hd : m.decls[e.decl]? = some dc)
    (hb : dc.builtin? = some .puts) (ha : e.args = [.ptr (.val q)])
    (hR : ∀ q' n, RdCStr m oU xU q' n → ByteReadOk ren Z xU.2.mem mL q' n) :
    CStrCells ren Z xU.2.mem mL q := fun k hk i hi hP =>
  hR _ _ ⟨e, st, q, dc, k, i, hx, hex, hst, hd, hb, ha, hk, hi, hP, rfl, rfl⟩

end Equiv.Whole.StartLinkRen
