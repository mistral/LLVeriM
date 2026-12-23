import LLVM2Lean.IR.Own.BuiltinCmp
import LLVM2Lean.IR.Sound.Run

/-!
# `errno`, over owned memory

The running thread's `errno` object (C17 7.5p2) as a specification states it: a state fact that
names its block, and the ownership of its 4 bytes.

**The state fact** `ErrnoAt s b`: the current thread's object is block `b` (`Libc.errnoHere?`,
`Addrs.errno`, at offset 0 and without roots), a block of 4 bytes. In the initial thread it is the
start link's global (`Start.errnoGlobal`, an `i32`); in another thread, the `Fam.lib` block of 4
bytes its first step allocates (`errnoNew`). Nothing in a call changes either, so the fact crosses
every step of the module's code and of the built-ins.

**The points-to** `errno ↦ v` is `ownErrno b v`, the block's integer owned in full
(`ownInts 32 (errnoPtr b) Perm.full [v]`). It ignores the block's kind, a global or a heap block.

**`__errno_location`** (`ltripleL_call_errnoLocation`) returns the object's address and changes
nothing: it reads the thread's state, not memory, and needs no ownership.

**The built-ins' writes** (`Libc.errnoStore`) write the whole object (`initGlobal`), which reads
no rights of an activation: `initGlobal_int32_localG` is that write's local specification, the 4
cells owned in full; `ltripleL_errnoStore_own` and `ltripleL_errnoSet_own` lift it to the two
steps the conversions run (`IR/Own/BuiltinConv.lean`).

**The initial value.** The start link's global holds 0 (C17 7.5p3, `Start.errnoGlobal`'s zero
initialiser). After `initModule` of a well-formed module (a linked one is, `link_wf_ok`), a
global whose initialiser evaluates without the state holds its bytes, owned in full
(`st_initModule_global`), and so does one whose evaluation reads only the globals' addresses and
blocks, as a `getelementptr` into a global does (`st_initModule_global_of`, `InitAddrs`). Its
block keeps the record `Mem.allocGlobal` gives it (`BlkAt`): size, alignment, kind, alive and not
hidden, which is what an access's guard reads (`BlkAt.accessOK`). For the link's `errno` object
that is `ErrnoAt`, `errno ↦ 0` and the guard of a store to it (`st_initModule_errno`,
`errnoGlobal_accessOK`), the precondition a contract that tests `errno` takes on its caller's
state. The proof is `Sound.ST.initModule`'s with facts on the global's block added to each
invariant: an allocation appends a block, an initialiser writes its own block only, and a
constant's evaluation, which may escape a block or set `tagged`, keeps them (`initInvAt`).
-/

open Std.WP Lean.Order

namespace LLVM2Lean.IR.Own

open LLVM2Lean FVM FVM.SemM FVM.Memory MemModel MProp LLVM2Lean.IR LLVM2Lean.IR.MemInst

/-! ## The object and its ownership -/

/-- The address of the `errno` object of block `b`: offset 0, no roots. -/
def errnoPtr (b : BlockId) : Ptr := ⟨b, 0, []⟩

/-- **Block `b` of the global part has the `errno` object's size**, 4 bytes: the start link's
`i32` global and a thread's `Fam.lib` block of 4 bytes alike. -/
def ErrnoSized (g : Glob) (b : BlockId) : Prop := ∃ k, g.blocks[b]? = some k ∧ k.size = 4

section
variable [Who]

/-- **The current thread's `errno` object is block `b`**, in state `s`: the address the built-ins
read (`Libc.errnoHere?`: the state's `Addrs.errno`, outside a GPU launch) is `b`'s start, and `b`
has 4 bytes (`ErrnoSized`). -/
def ErrnoAt (s : St) (b : BlockId) : Prop :=
  Libc.errnoHere? s = some (errnoPtr b) ∧ ErrnoSized (globOf s.mem) b

/-- **`errno ↦ v`**: the `errno` object of block `b`, holding `v`, owned in full. -/
abbrev ownErrno (b : BlockId) (v : BitVec 32) : LProp := ownInts 32 (errnoPtr b) Perm.full [v]

end

section
variable {w : Who}

/-- `ErrnoAt` reads the address table's `errno` entry and the blocks' sizes only. -/
theorem ErrnoAt.congr {s s' : St} {b : BlockId} (h : ErrnoAt s b) (ha : s'.addrs.errno = s.addrs.errno)
    (hg : (globOf s'.mem).blocks = (globOf s.mem).blocks) : ErrnoAt s' b := by
  obtain ⟨he, k, hk, hks⟩ := h
  refine ⟨?_, k, by rw [hg]; exact hk, hks⟩
  unfold Libc.errnoHere? at he ⊢
  rw [ha]; exact he

/-- A sized block exists, with that size, in the memory. -/
theorem ErrnoSized.meta {m : Mem} {b : BlockId} (h : ErrnoSized (globOf m) b) :
    ∃ k, m.meta? b = some k ∧ k.size = 4 := by
  obtain ⟨kg, hkg, hs⟩ := h
  simp only [globOf, Array.getElem?_map] at hkg
  obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hkg
  exact ⟨k, hk, hs⟩

/-! ## The object's write -/

/-- The initialiser of an `i32` over a block of its own size is its value's bytes. -/
theorem encodeInit_int32 (x : BitVec 32) :
    encodeInit (.int 32) (.int 32 (.val x)) 4 = encode (.int 32) (.int 32 (.val x)) := by
  have hpz : (encode (.int 32) (.int 32 (.val x))).all (· == Byte.poison) = false := by
    simp [encode, PVal.encode, Bytes.ofRaw, Byte.poison]
  simp only [encodeInit, hpz, Bool.false_eq_true, ↓reduceIte]
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [Ty.isPad]

/-- **The write of the whole `errno` object** (`Op.initGlobal` of an `i32`, `Libc.errnoStore`):
the block's 4 cells owned in full, whatever they hold, and its record (alive) at any permission,
the block of 4 bytes (`ErrnoSized`); after, the cells hold `x`'s bytes; the global part is
unchanged; no failure. The write reads no activation's rights. -/
theorem initGlobal_int32_localG (b : BlockId) (x : BitVec 32) (q : Perm)
    (f : BlockId × Nat → Option Byte) :
    LocalG Mem (Op.initGlobal b (.int 32) (.int 32 (.val x))) (fun g => ErrnoSized g b)
      (blockPt (cellsIn b 0 4) Perm.full f b q .alive)
      (fun _ => blockPt (cellsIn b 0 4) Perm.full
        (fun l => (encode (.int 32) (.int 32 (.val x)))[l.2 - 0]?) b q .alive)
      (fun _ g g' => g' = g) (fun _ => False) := by
  apply LocalG.of_spec
  intro m bb c _ hG hj hb
  obtain ⟨k, hk, hks⟩ := ErrnoSized.meta hG
  have hi : infoOf m b = some .alive := Res.info_of_join hj hb.2.2.1
  have hc : ∀ l, cellsIn b 0 4 l → cellOf m l = some (f l) :=
    fun l hl => Res.cell_of_join hj (hb.1 l hl)
  have hrun : MemModel.run (μ := Mem) (Op.initGlobal b (.int 32) (.int 32 (.val x))) m =
      .ok ((), m.writeBytes b 0 (encode (.int 32) (.int 32 (.val x)))) := by
    show unitAns (m.initGlobal b (.int 32) (.int 32 (.val x))) = _
    have hadm : (Ty.int 32).admits (.int 32 (.val x)) = true := by simp [Ty.admits]
    simp only [Mem.initGlobal, hk, hks, hadm]
    rw [encodeInit_int32]
    rfl
  refine ⟨⟨fun _ h => h.elim, fun l hl => ⟨f l, hb.1 l ?_⟩, fun _ h => h.elim,
    fun _ h => h.elim⟩, ?_⟩
  · obtain ⟨hl1, k', hk', hlt⟩ := hl
    refine ⟨hl1, Nat.zero_le _, ?_⟩
    simp only [globOf, Array.getElem?_map] at hk'
    obtain ⟨k'', hk'', rfl⟩ := Option.map_eq_some_iff.mp hk'
    have : k'' = k := Option.some.inj ((show m.meta? b = some k'' by rw [← hl1]; exact hk'').symm.trans hk)
    subst this
    simpa [normLive, hks] using hlt
  · rw [hrun]
    refine ⟨rfl, blockPt_after hb (fun l => cellOf_writeBytes_isSome _ _ _ _ l)
      (fun k => by simp [infoOf, Mem.meta?_writeBytes]) (fun l hl => ?_)
      (by simp only [infoOf, Mem.meta?_writeBytes]; exact hi)⟩
    exact cellOf_writeBytes_in (by rw [length_encode]; exact hl) (by rw [hc l hl]; rfl)

/-- `Inst.exec`'s and the built-ins' `initGlobal` (`memWrite`) is the generic memory operation. -/
theorem memWrite_initGlobal (b : BlockId) (t : Ty) (v : Val) :
    (memWrite (·.initGlobal b t v) : M Unit) = memOp stL id (Op.initGlobal b t v) :=
  SemM.ext fun o st => by
    rw [run_memWrite, run_memOp]
    have hrun : MemModel.run (μ := Mem) (Op.initGlobal b t v) (stL.get st) =
        unitAns (st.mem.initGlobal b t v) := rfl
    rw [hrun]
    cases st.mem.initGlobal b t v <;> rfl

/-- `errno ↦ x` is the owner of the block's 4 cells holding `x`'s bytes. -/
theorem ownErrno_eq (b : BlockId) (x : BitVec 32) :
    ownErrno b x = blockPt (cellsIn b 0 4) Perm.full
      (fun l => (encode (.int 32) (.int 32 (.val x)))[l.2 - 0]?) b Perm.full .alive := by
  have hi : intBytes 32 [x] = encode (.int 32) (.int 32 (.val x)) := by simp [intBytes]
  simp only [ownArr, errnoPtr, hi]
  rfl

/-- The `errno` value after a store of `code`, if any, over `v`. -/
def errnoAfter (code : Option Nat) (v : BitVec 32) : BitVec 32 :=
  match code with
  | some c => BitVec.ofNat 32 c
  | none => v

/-- **The store of `c` into the `errno` object** (`Libc.errnoStore`), over its owner: from the
state `t` whose current object is block `b` (`ErrnoAt`) and where no live `noalias` parameter sees
the store (`Libc.errnoUnaliased`), `errno ↦ v` becomes `errno ↦ c`; only the memory changes, its
global part kept; any framed `F` passes; no error. -/
theorem ltripleL_errnoStore_own (t : St) {b : BlockId} (hE : ErrnoAt t b)
    (hN : Libc.errnoUnaliased t b = true) (c : Nat) (v : BitVec 32) (F : LProp) :
    LTriple stL (Libc.errnoStore (some c) : M Unit)
      (fun _ s _ r => s = t ∧ (ownErrno b v ∗ F) r)
      (fun _ _ s _ r => (MemOnly t s ∧ globOf s.mem = globOf t.mem) ∧
        (ownErrno b (BitVec.ofNat 32 c) ∗ F) r)
      (fun _ _ _ _ => False) DivPost.total := by
  have hN' : Libc.errnoUnaliased t (errnoPtr b).blk = true := hN
  unfold Libc.errnoStore
  refine ltripleL_bind_run (v := t) (fun o => rfl) ?_
  simp only [hE.1, pure_bind, hN', Bool.not_true, Bool.false_eq_true, ↓reduceIte, access_mem,
    memAccess_initGlobal]
  rw [memWrite_initGlobal, ownErrno_eq, ownErrno_eq]
  refine (LTriple.frame F (LTriple.memOpF (initGlobal_int32_localG b (BitVec.ofNat 32 c) Perm.full
      (fun l => (encode (.int 32) (.int 32 (.val v)))[l.2 - 0]?))
    (φ := fun g => ErrnoSized g b ∧ g = globOf t.mem) (ψ := fun _ g => g = globOf t.mem)
    (F := fun _ s _ => MemOnly t s) (memIndep_memOnly t) (fun _ h => h.1)
    (fun _ _ _ hφ hg' => hg'.trans hφ.2) (fun _ he => he.elim) (QE := fun _ _ _ _ => False)
    (D := DivPost.total))).conseq ?_ ?_ ?_
  · rintro _ s _ r ⟨rfl, hr⟩
    rw [MProp.sep_comm] at hr
    obtain ⟨a, a', hj, hF, hp⟩ := hr
    exact ⟨a, a', hj, hF, ⟨⟨hE.2, rfl⟩, MemOnly.refl _⟩, hp⟩
  · rintro _ _ s _ r ⟨a, a', hj, hF, ⟨hg, hM⟩, hp⟩
    refine ⟨⟨hM, hg⟩, ?_⟩
    rw [MProp.sep_comm]
    exact ⟨a, a', hj, hF, hp⟩
  · rintro _ _ _ r ⟨_, _, _, _, hf⟩
    exact hf.elim

/-- **`errno` set on a failure path** (`Libc.errnoSet`, as the conversions call it: `failed` is
whether there is a `code`), over its owner: from the state `t` whose current object is block `b`,
where neither the call's own `memory(...)` nor a live activation excludes writing `errno` when
there is a code (`hw`), and no live `noalias` parameter sees the store (`hN`), `errno ↦ v` becomes `errno ↦ errnoAfter code v`; only the memory changes,
its global part kept; any framed `F` passes; no error. -/
theorem ltripleL_errnoSet_own (e : EnvFrame) (dc : Decl) (code : Option Nat) (t : St)
    {b : BlockId} (hE : ErrnoAt t b)
    (hw : code.isSome = true → (e.attrs.mem.errnomem.excludes .write ||
      t.acts.any (·.errnomem.excludes .write)) = false)
    (hN : code.isSome = true → Libc.errnoUnaliased t b = true) (v : BitVec 32) (F : LProp) :
    LTriple stL (Libc.errnoSet e dc code.isSome code : M Unit)
      (fun _ s _ r => s = t ∧ (ownErrno b v ∗ F) r)
      (fun _ _ s _ r => (MemOnly t s ∧ globOf s.mem = globOf t.mem) ∧
        (ownErrno b (errnoAfter code v) ∗ F) r)
      (fun _ _ _ _ => False) DivPost.total := by
  unfold Libc.errnoSet
  refine ltripleL_bind_run (v := t) (fun o => rfl) ?_
  cases code with
  | none =>
    simp only [Option.isSome_none, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    refine LTriple.ret fun _ s _ r ⟨hs, hr⟩ => ?_
    subst hs
    exact ⟨⟨MemOnly.refl _, rfl⟩, hr⟩
  | some c =>
    simp only [Option.isSome_some, Bool.true_and, hw rfl, Bool.false_eq_true, ↓reduceIte]
    exact ltripleL_errnoStore_own t hE (hN rfl) c v F

end

/-! ## `__errno_location`, called -/

section
variable {w : Who}

/-- **`__errno_location`, called**, total: for a declaration of the module that is the built-in
`__errno_location` (`hd`, `hf`), whose static checks pass at the call site (`callOK`, decided on
the literal module), from a caller state `s₀` whose current thread's `errno` object is block `b`
(`ErrnoAt`), the call returns the object's address and the state is `s₀` again: the built-in
reads the thread's state, not memory, and changes nothing (glibc's and musl's `const`
declarations). It owns nothing; any owned memory passes the call (the frame rule). -/
theorem ltripleL_call_errnoLocation {cfg : SemCfg} {m : Module} {d : DeclId} {dc : Decl}
    (hd : m.decls[d]? = some dc) (hf : dc.builtin? = some .errnoLocation) {site : FnAttrs}
    (hok : callOK .errnoLocation dc site = true) (b : BlockId) (tys : List Ty) (s₀ : St) :
    LTriple stL (Module.call cfg m ⟨.decl d, [], tys, site⟩)
      (fun _ s _ r => (s = s₀ ∧ ErrnoAt s b) ∧ emp r)
      (fun v _ s _ r => (v = .ret (.ptr (.val (errnoPtr b))) ∧ s = s₀) ∧ emp r)
      (fun _ _ _ _ => False) DivPost.total := by
  refine (ltripleL_call_builtin_of hd hf rfl hok rfl rfl rfl (fun s => ErrnoAt s b) emp emp
    (fun v => v = .ptr (.val (errnoPtr b))) (fun t s => MemOnly t s ∧ s.mem = t.mem)
    (fun _ _ h => ⟨MemOnly.pop _ h.1, h.2⟩) rfl
    (fun o s _ => run_checkArgs_of _ _ _ _ o s fun _ hx => by simp at hx) ?_ s₀).conseq
    (fun _ _ _ _ h => h)
    (fun _ _ _ _ _ ⟨⟨⟨_, hv, hw⟩, hM, hm⟩, hr⟩ => ⟨⟨by rw [hv, hw], hM.eq hm⟩, hr⟩)
    (fun _ _ _ _ h => h)
  intro s₁ hE
  simp only [Libc.exec, Libc.execErrno]
  refine ltripleL_of_run (fun s => s = pushEnv (envOf d dc [] tys site) s₁)
    (fun (v : Libc.Res) s => (∃ w : Val, v = .ret w ∧ w = .ptr (.val (errnoPtr b))) ∧
      (MemOnly (pushEnv (envOf d dc [] tys site) s₁) s ∧
        s.mem = (pushEnv (envOf d dc [] tys site) s₁).mem))
    (fun o s hs => ⟨_, s, ?_, rfl, ⟨_, rfl, rfl⟩, hs ▸ MemOnly.refl _, by rw [hs]⟩) emp _ _
  subst hs
  have he : Libc.errnoHere? (pushEnv (envOf d dc [] tys site) s₁) = some (errnoPtr b) := hE.1
  rw [FVM.SemM.run_bind, run_get]
  simp only [T.ret_bind, he]
  rfl

end

/-! ## The initial value: a global's initialiser after `initModule` -/

section
variable {w : Who}
open LLVM2Lean.IR.Sound

/-- **Block `b` is global `g`'s block, alive**, in the memory `mm`: its record has the size, the
alignment and the kind `Mem.allocGlobal` gives `g`, alive and not hidden. These are the fields an
access's guard reads (`BlkAt.accessOK`). -/
def BlkAt (mm : Mem) (b : BlockId) (g : Global) : Prop :=
  ∃ k, mm.meta? b = some k ∧ k.size = g.ty.allocSize ∧ k.align = g.blockAlign ∧
    k.kind = (if g.isConst then .const else .global) ∧ k.live = .alive ∧ k.hidden = false

/-- **Block `b` holds the bytes `bs` from its start**, in the memory `mm`. -/
def HoldsAt (mm : Mem) (b : BlockId) (bs : List Byte) : Prop :=
  ∀ o (h : o < bs.length), mm.contents[(b, o)]? = some bs[o]

/-- An allocation keeps the blocks before it. -/
theorem BlkAt.alloc {mm mm' : Mem} {b : BlockId} {g : Global} {size align : Nat} {kind : Kind}
    {live : Live} {c : Nat} {u l : Bool} {sp : AddrSpace} {r : Region} {cp : Bool} {p : Ptr}
    (h : BlkAt mm b g) (ha : mm.alloc size align kind live c u l sp r cp = .ok (p, mm')) :
    BlkAt mm' b g := by
  obtain ⟨x, -, rfl, rfl⟩ := Mem.alloc_eq_ok ha
  obtain ⟨k, hk, hs⟩ := h
  refine ⟨k, ?_, hs⟩
  have hb : b < mm.blocks.size := Mem.meta?_lt hk
  simp only [Mem.meta?] at hk ⊢
  simp [Array.getElem?_push, Nat.ne_of_lt hb, hk]

/-- An escape changes no block's static fields, lifecycle or mask. -/
theorem BlkAt.escape {mm : Mem} {b : BlockId} {g : Global} (h : BlkAt mm b g) (b' : BlockId) :
    BlkAt (mm.escape b') b g := by
  obtain ⟨k, hk, hs⟩ := h
  simp only [BlkAt, Mem.escape, Mem.meta?, Mem.modifyMeta, Array.getElem?_modify] at hk ⊢
  split
  · rename_i hbb; subst hbb; rw [hk]; exact ⟨_, rfl, hs⟩
  · exact ⟨k, hk, hs⟩

/-- `BlkAt` reads the block records only. -/
theorem BlkAt.of_blocks {mm mm' : Mem} {b : BlockId} {g : Global} (h : BlkAt mm b g)
    (hb : mm'.blocks = mm.blocks) : BlkAt mm' b g := by
  obtain ⟨k, hk, hs⟩ := h
  exact ⟨k, by simpa [Mem.meta?, hb] using hk, hs⟩

/-- **The guard of an access to global `g`'s block** (`AccessOK.of_meta`): an access within `g`'s
size, at an offset that `a` divides, where `a` divides `g`'s alignment, a write only to a mutable
global. -/
theorem BlkAt.accessOK {mm : Mem} {b : BlockId} {g : Global} (h : BlkAt mm b g) {q : Ptr}
    (hq : q.blk = b) (h0 : b ≠ 0) {n a : Nat} {acc : Mem.Access}
    (hw : acc = .write → g.isConst = false) (hsz : q.off.toNat + n ≤ g.ty.allocSize)
    (hal : 0 < g.blockAlign) (ha : g.blockAlign % a = 0) (ho : q.off.toNat % a = 0) :
    AccessOK (globOf mm) q n a acc := by
  subst hq
  obtain ⟨k, hk, hs, hka, hkd, -, hh⟩ := h
  refine AccessOK.of_meta h0 hk hh (fun hacc => ?_) (by rw [hs]; exact hsz) (by rw [hka]; exact hal)
    (by rw [hka]; exact ha) ho
  simp [BlockMeta.readOnly, hkd, hw hacc]

/-- An initialiser written into another block keeps the records and block `b`'s bytes. -/
theorem initGlobal_other {mm mm' : Mem} {b' b : BlockId} {t : Ty} {v : Val}
    (h : mm.initGlobal b' t v = .ok mm') (hne : b' ≠ b) :
    mm'.blocks = mm.blocks ∧ ∀ o : Nat, mm'.contents[(b, o)]? = mm.contents[(b, o)]? := by
  unfold Mem.initGlobal at h
  split at h
  · cases h
  split at h
  · split at h
    · cases h
      refine ⟨rfl, fun o => ?_⟩
      simp only [Mem.writeBytes, Mem.getElem?_writeList]
      rw [ite_eq_right (fun h' => hne h'.1.symm)]
    · cases h
  · cases h

/-- **An initialiser written into global `g`'s block `b`**: the block holds `encodeInit` at `g`'s
allocation size, the records kept. -/
theorem initGlobal_self {mm mm' : Mem} {b : BlockId} {t : Ty} {v : Val} {g : Global}
    (hb : BlkAt mm b g) (h : mm.initGlobal b t v = .ok mm') :
    mm'.blocks = mm.blocks ∧ HoldsAt mm' b (encodeInit t v g.ty.allocSize) := by
  obtain ⟨k, hk, hs, -⟩ := hb
  rw [← hs]
  unfold Mem.initGlobal at h
  split at h
  · cases h
  rw [hk] at h
  dsimp only at h
  split at h
  · cases h
    refine ⟨rfl, fun o ho => ?_⟩
    simp [Mem.writeBytes, Mem.getElem?_writeList, ho]
  · cases h

/-- `ST` over `pure a` gives its postcondition at `a`. -/
theorem st_pure_post {α : Type} {P : St → Prop} {Q : α → St → Prop} {a : α}
    (h : ST P (pure a : M α) Q) {s : St} (hs : P s) : Q a s := by
  have := h.le_wp Orc.zero s [] hs
  rwa [M.wp_pure] at this

/-- **`forIn` over the list `L`** with an invariant on the processed prefix, each step knowing its
place in `L` (`ST.forIn_prefix` does not). -/
theorem st_forIn_at {γ β : Type} {f : γ → β → M (ForInStep β)} (L : List γ)
    (I : List γ → β → St → Prop)
    (hf : ∀ pre x rest b, pre ++ x :: rest = L →
      ST (I pre b) (f x b) (fun r s => ∃ b', r = .yield b' ∧ I (pre ++ [x]) b' s)) :
    ∀ (xs pre : List γ) (b : β), pre ++ xs = L → ST (I pre b) (forIn xs b f) (I L)
  | [], pre, b, h => by
    rw [List.append_nil] at h
    subst h
    rw [List.forIn_nil]
    exact Sound.ST.pure b fun _ hs => hs
  | x :: xs, pre, b, h => by
    rw [List.forIn_cons]
    refine (hf pre x xs b h).bind fun r => ?_
    cases r with
    | done b' => exact Sound.ST.false fun _ ⟨_, h', _⟩ => by cases h'
    | yield b' =>
      refine (st_forIn_at L I hf xs (pre ++ [x]) b' (by rw [← h]; simp)).pre
        fun s ⟨b'', h', hs⟩ => ?_
      cases h'; exact hs

/-- The invariant of the initialisers' loop (`Sound.InitInv`), with block `b` global `g`'s
(`BlkAt`), the address table's globals `gs` and its `errno` entry, and, once `φ`, block `b` holding
`bs`: a `ConstInv`, as an escape and a root keep each fact. -/
def initInvAt (m : Module) (gs : Array Ptr) (b : Nat) (g : Global) (φ : Prop) (bs : List Byte) :
    ConstInv m where
  I s := (InitInv m gs s ∧ BlkAt s.mem b g ∧ s.addrs.globals = gs ∧
    s.addrs.errno = Start.errnoAddr m gs) ∧ (φ → HoldsAt s.mem b bs)
  ok s h := (InitInv.const m gs).ok s h.1.1
  expose s q h := ⟨⟨(InitInv.const m gs).expose s q h.1.1, by
      rw [St.mem_expose]; exact h.1.2.1.escape _, h.1.2.2.1, h.1.2.2.2⟩, fun hφ => h.2 hφ⟩
  tagged s h := ⟨⟨(InitInv.const m gs).tagged s h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2⟩, h.2⟩

/-- Before the address table is set (`Sound.InitPre`), with block `b` global `g`'s (`BlkAt`). -/
def InitPreAt (m : Module) (gs : Array Ptr) (b : Nat) (g : Global) (s : St) : Prop :=
  InitPre m gs s ∧ BlkAt s.mem b g

theorem InitPreAt.bump {m : Module} {gs : Array Ptr} {b : Nat} {g : Global} {s : St}
    (h : InitPreAt m gs b g s) (k : ChoiceKind) : InitPreAt m gs b g (HasTicks.bump s k) :=
  ⟨h.1.bump k, h.2⟩

theorem InitPreAt.alloc {m : Module} {gs : Array Ptr} {b : Nat} {g : Global} {s : St}
    (h : InitPreAt m gs b g s) {size align : Nat} {kind : Kind} {live : Live} {c : Nat}
    {u l : Bool} {sp : AddrSpace} {p : Ptr} {mm : Mem}
    (ha : s.mem.alloc size align kind live c u l sp = .ok (p, mm)) :
    InitPreAt m gs b g (s.setMem mm) :=
  ⟨h.1.alloc ha, h.2.alloc ha⟩

/-- **What an initialiser reads during `initModule`**: the address table places global `j` at
block `n₀ + j`, offset 0, and that block can hold global `j`'s initialiser (`GlobalBlock`). A
constant expression over the globals' addresses (a `getelementptr` into a global) reads these. -/
def InitAddrs (m : Module) (n₀ : Nat) (s : St) : Prop :=
  (∀ j, j < m.globals.size → s.addrs.globals[j]? = some ⟨n₀ + j, 0, []⟩) ∧
  ∀ j gj, m.globals[j]? = some gj → GlobalBlock s.mem gj ⟨n₀ + j, 0, []⟩

/-- The blocks `gs` hold the globals' initialisers (`ListRel`), read at an index. -/
theorem globalBlock_at {m : Module} {gs : Array Ptr} {mm : Mem} {n₀ : Nat}
    (hr : ListRel (GlobalBlock mm) m.globals.toList gs.toList)
    (hgs : ∀ j, j < m.globals.size → gs[j]? = some ⟨n₀ + j, 0, []⟩) {j : Nat} {gj : Global}
    (hj : m.globals[j]? = some gj) : GlobalBlock mm gj ⟨n₀ + j, 0, []⟩ := by
  have hlt : j < m.globals.size := by
    rcases Nat.lt_or_ge j m.globals.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at hj; cases hj
  refine hr.mem_zip (List.mem_of_getElem? (i := j) ?_)
  rw [List.getElem?_zip_eq_some, Array.getElem?_toList, Array.getElem?_toList]
  exact ⟨hj, hgs j hlt⟩

/-- **A global's initialiser, after `initModule`**: in a well-formed module, from a state of no
frame, no active function and no exit handler (`Sound.InitBase`) whose memory has `n₀` blocks,
global `i`, whose initialiser `c` evaluates to `v` without changing the state, from any state
whose address table and blocks are the globals' (`hv`, `InitAddrs`: an integer,
`zeroinitializer`, `null`, `poison` or `undef`, an array of those, or a `getelementptr` into a
global), is block `n₀ + i` at offset 0 in the address table, a block alive of its type's
allocation size, which holds `v`'s bytes (`encodeInit`), owned in full; the table's `errno` entry
is the link's object among those globals (`Start.errnoAddr`). Its proof is
`Sound.ST.initModule`'s, with these facts added to each invariant: each allocation appends a
block, an initialiser writes its own block only, and a constant's evaluation keeps them
(`initInvAt`). No run of `initModule` is `illFormed`. -/
theorem st_initModule_global_of {m : Module} (hm : m.wf = .ok ()) {i : Nat} {g : Global}
    (hg : m.globals[i]? = some g) {c : Const} (hc : g.init = some c) {v : Val} (n₀ : Nat)
    (hv : ∀ o s, InitAddrs m n₀ s → (c.eval : M Val).run o s = .ret [] (.ok v, s)) :
    ST (fun s => InitBase s ∧ s.mem.blocks.size = n₀) (initModule m) (fun _ s =>
      s.addrs.globals[i]? = some ⟨n₀ + i, 0, []⟩ ∧
      s.addrs.errno = Start.errnoAddr m s.addrs.globals ∧
      BlkAt s.mem (n₀ + i) g ∧
      own (ownArr ⟨n₀ + i, 0, []⟩ Perm.full (encodeInit g.ty v g.ty.allocSize)) s.mem) := by
  have hi : i < m.globals.size := by
    rcases Nat.lt_or_ge i m.globals.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at hg; cases hg
  unfold IR.initModule
  split
  · exact Sound.ST.unsupported _
  dsimp only
  -- the globals' blocks: global `j` is block `n₀ + j`, alive, of its type's size
  refine Sound.ST.bind (R := fun gs s => (gs.size = m.globals.size ∧
      ∀ j, j < m.globals.size → gs[j]? = some ⟨n₀ + j, 0, []⟩) ∧
      InitPreAt m gs (n₀ + i) g s) ?_ fun gs => ?_
  · rw [← Array.forIn_toList]
    refine ((Sound.ST.forIn_prefix (fun pre gs s =>
        (InitBase s ∧ ListRel (GlobalBlock s.mem) pre gs.toList) ∧
        s.mem.blocks.size = n₀ + pre.length ∧ gs.size = pre.length ∧
        ∀ j, j < pre.length → gs[j]? = some ⟨n₀ + j, 0, []⟩ ∧
          ∀ gj, pre[j]? = some gj → BlkAt s.mem (n₀ + j) gj)
      (fun pre gl gs => ?_) _ [] #[]).pre fun s ⟨h, hn⟩ =>
        ⟨⟨h, .nil⟩, by simpa using hn, rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩).post
      fun gs s ⟨h1, _, h3, h4⟩ => ?_
    · refine Sound.ST.chooseInt.bind fun c => ?_
      refine (Sound.ST.liftMem
        (P := fun s => ∃ s₀, ((InitBase s₀ ∧ ListRel (GlobalBlock s₀.mem) pre gs.toList) ∧
          s₀.mem.blocks.size = n₀ + pre.length ∧ gs.size = pre.length ∧
          ∀ j, j < pre.length → gs[j]? = some ⟨n₀ + j, 0, []⟩ ∧
            ∀ gj, pre[j]? = some gj → BlkAt s₀.mem (n₀ + j) gj) ∧
          s = HasTicks.bump s₀ .int)
        (Q := fun p s => ((InitBase s ∧ ListRel (GlobalBlock s.mem) pre gs.toList) ∧
          GlobalBlock s.mem gl p) ∧ p = ⟨n₀ + pre.length, 0, []⟩ ∧
          s.mem.blocks.size = n₀ + pre.length + 1 ∧ gs.size = pre.length ∧
          (∀ j, j < pre.length → gs[j]? = some ⟨n₀ + j, 0, []⟩ ∧
            ∀ gj, pre[j]? = some gj → BlkAt s.mem (n₀ + j) gj) ∧
          BlkAt s.mem (n₀ + pre.length) gl)
        fun s hs => ?_).bind fun p => ?_
      · obtain ⟨s₀, ⟨⟨h1, h2⟩, hn, hsz, hj⟩, rfl⟩ := hs
        cases h : (HasTicks.bump s₀ ChoiceKind.int).mem.allocGlobal gl.ty.allocSize
          gl.blockAlign gl.isConst c (gl.isConst && gl.unnamedAddr) gl.space with
        | error e =>
          simp only [Mem.allocGlobal, Mem.alloc] at h
          split at h <;> cases h; trivial
        | ok pm =>
          obtain ⟨q, mm⟩ := pm
          have ha := (KeepsSizes.alloc h)
          obtain ⟨k, hk, hsz'⟩ := ha.2
          have hn' : (HasTicks.bump s₀ ChoiceKind.int).mem.blocks.size = n₀ + pre.length := hn
          obtain ⟨x, -, hq, hmm⟩ := Mem.alloc_eq_ok h
          refine ⟨⟨⟨(h1.bump _).setMem (Mem.alloc_frames h),
            h2.imp fun _ _ => GlobalBlock.keep ha.1⟩, k, hk,
            hsz' ▸ Nat.le_refl gl.ty.allocSize⟩,
            by rw [hq, hn'], ?_, hsz,
            fun j hj' => ⟨(hj j hj').1, fun gj hgj => ((hj j hj').2 gj hgj).alloc h⟩, ?_⟩
          · show mm.blocks.size = _
            rw [hmm]; simp [hn']
          · show BlkAt mm _ _
            rw [hmm]
            simp [BlkAt, Mem.meta?, ← hn']
      · refine Sound.ST.pure _ fun s ⟨⟨⟨h1, h2⟩, h3⟩, hp, hn, hsz, hj, hb⟩ =>
          ⟨_, rfl, ⟨h1, by simpa using h2.append (.cons h3 .nil)⟩,
            (by simp only [List.length_append, List.length_singleton]; omega), by simp [hsz],
            fun j hj' => ?_⟩
        rcases Nat.lt_or_ge j pre.length with hjl | hjl
        · refine ⟨by rw [Array.getElem?_push, ite_eq_right (by omega)]; exact (hj j hjl).1,
            fun gj hgj => (hj j hjl).2 gj ?_⟩
          rwa [List.getElem?_append_left hjl] at hgj
        · have hje : j = pre.length := by simp at hj'; omega
          subst hje
          refine ⟨by rw [Array.getElem?_push, ite_eq_left hsz.symm, hp], fun gj hgj => ?_⟩
          simp at hgj
          subst hgj
          exact hb
    · simp only [List.nil_append, Array.length_toList] at h1 h3 h4
      exact ⟨⟨h3, fun j hj => (h4 j hj).1⟩, h1, (h4 i hi).2 g (by simpa using hg)⟩
  refine Sound.ST.pure_pre fun ⟨hgsz, hgs⟩ => ?_
  -- the functions' and declarations' blocks
  have hb : ∀ s k, InitPreAt m gs (n₀ + i) g s →
      InitPreAt m gs (n₀ + i) g (HasTicks.bump s k) := fun _ k h => h.bump k
  have ha : ∀ s c u p mm, InitPreAt m gs (n₀ + i) g s →
      s.mem.allocFunc c u = .ok (p, mm) → InitPreAt m gs (n₀ + i) g (s.setMem mm) :=
    fun _ _ _ _ _ h hc => h.alloc hc
  refine (Sound.ST.allocCode hb (fun s c _ p mm => ha s c _ p mm) m.funcs.size).bind
    fun funcs => ?_
  refine Sound.ST.pure_pre fun hfs => ?_
  refine (Sound.ST.allocCode hb (fun s c _ p mm => ha s c _ p mm) m.decls.size).bind
    fun decls => ?_
  refine Sound.ST.pure_pre fun hds => ?_
  -- the block addresses
  refine Sound.ST.bind (R := fun bl s => InitPreAt m gs (n₀ + i) g s ∧
    ∀ x ∈ m.funcs.toList.zipIdx, ∀ l < x.1.addrCount, Present bl (x.2, l)) ?_ fun bl => ?_
  · refine ((Sound.ST.forIn_prefix (fun pre bl s => InitPreAt m gs (n₀ + i) g s ∧
      ∀ x ∈ pre, ∀ l < x.1.addrCount, Present bl (x.2, l)) (fun pre x bl => ?_) _ [] []).pre
      fun s h => ⟨h, by simp⟩).post fun _ _ h => by simpa using h
    obtain ⟨fn, f⟩ := x
    dsimp only
    refine Sound.ST.bind (R := fun bl s => InitPreAt m gs (n₀ + i) g s ∧
      (∀ x ∈ pre, ∀ l < x.1.addrCount, Present bl (x.2, l)) ∧
      ∀ l < fn.addrCount, Present bl (f, l)) ?_ fun bl' => ?_
    · refine ((Sound.ST.forIn_prefix (fun q bl s => InitPreAt m gs (n₀ + i) g s ∧
        (∀ x ∈ pre, ∀ l < x.1.addrCount, Present bl (x.2, l)) ∧ ∀ l ∈ q, Present bl (f, l))
        (fun q l bl => ?_) _ [] bl).pre
        fun s ⟨h1, h2⟩ => ⟨h1, h2, by simp⟩).post fun _ _ ⟨h1, h2, h3⟩ =>
          ⟨h1, h2, fun l hl => h3 l (by simpa using hl)⟩
      refine Sound.ST.chooseInt.bind fun c => ?_
      refine (Sound.ST.liftMem (P := fun s => ∃ s₀, (InitPreAt m gs (n₀ + i) g s₀ ∧
          (∀ x ∈ pre, ∀ l < x.1.addrCount, Present bl (x.2, l)) ∧ ∀ l ∈ q, Present bl (f, l)) ∧
          s = HasTicks.bump s₀ .int)
        (Q := fun _ s => InitPreAt m gs (n₀ + i) g s ∧
          (∀ x ∈ pre, ∀ l < x.1.addrCount, Present bl (x.2, l)) ∧ ∀ l ∈ q, Present bl (f, l))
        fun s hs => ?_).bind fun p => ?_
      · obtain ⟨s₀, ⟨h1, h2, h3⟩, rfl⟩ := hs
        cases h : (HasTicks.bump s₀ ChoiceKind.int).mem.allocFunc c (label := true) with
        | error e =>
          simp only [Mem.allocFunc, Mem.alloc] at h
          split at h <;> cases h; trivial
        | ok pm => exact ⟨(h1.bump _).alloc h, h2, h3⟩
      · refine Sound.ST.pure _ fun s ⟨h1, h2, h3⟩ => ⟨_, rfl, h1,
          fun x hx l hl => (h2 x hx l hl).cons _, fun l' hl' => ?_⟩
        simp only [List.mem_append, List.mem_singleton] at hl'
        rcases hl' with hl' | rfl
        · exact (h3 l' hl').cons _
        · exact Present.head _ _ _
    · refine Sound.ST.pure _ fun s ⟨h1, h2, h3⟩ => ⟨_, rfl, h1, fun x hx l hl => ?_⟩
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact h2 x hx l hl
      · exact h3 l hl
  -- the address table
  refine (Sound.ST.modify (Q := fun _ s => InitInv m gs s ∧ BlkAt s.mem (n₀ + i) g ∧
      s.addrs.globals = gs ∧ s.addrs.errno = Start.errnoAddr m gs) fun s hs => ?_).bind
    fun _ => ?_
  · obtain ⟨⟨⟨⟨hfr, hact, hh⟩, hgl⟩, hB⟩, hbl⟩ := hs
    refine ⟨⟨⟨{ globals := ?_, funcs := hfs, decls := hds, blocks := ?_, active := ?_,
                handlers := ?_ }, by simp [StG.setAddrs, hfr]⟩, hgl⟩, hB, rfl, rfl⟩
    · simpa using hgl.length_eq.symm
    · intro f fn l hf hl
      exact hbl (fn, f) (List.mem_zipIdx_iff_getElem?.mpr (by simpa using hf)) l hl
    · simp [StG.setAddrs, hact]
    · simp [StG.setAddrs, hh]
  -- the initialisers: global `i`'s writes its block, the others write theirs
  refine ((st_forIn_at (m.globals.toList.zip gs.toList)
    (fun pre _ s => (initInvAt m gs (n₀ + i) g (i < pre.length)
      (encodeInit g.ty v g.ty.allocSize)).I s) (fun pre x rest u hsplit => ?_) _ [] () rfl).pre
    fun s h => ⟨h, fun h' => absurd h' (Nat.not_lt_zero _)⟩).bind fun _ =>
      Sound.ST.pure _ fun s h => ?_
  · obtain ⟨gl, p⟩ := x
    have hmem : (gl, p) ∈ m.globals.toList.zip gs.toList := by rw [← hsplit]; simp
    have hx : (m.globals.toList.zip gs.toList)[pre.length]? = some (gl, p) := by
      rw [← hsplit]; simp
    rw [List.getElem?_zip_eq_some, Array.getElem?_toList, Array.getElem?_toList] at hx
    have hjl : pre.length < m.globals.size := by
      have h := congrArg List.length hsplit
      simp [hgsz] at h
      omega
    have hp : p = ⟨n₀ + pre.length, 0, []⟩ := Option.some.inj (hx.2.symm.trans (hgs _ hjl))
    have hgm : gl ∈ m.globals.toList := (List.of_mem_zip hmem).1
    obtain ⟨hsized, hinit⟩ := Global.wf_facts (Module.wf_global hm hgm)
    dsimp only
    by_cases hji : pre.length = i
    · -- global `i`
      have hgl : g = gl := Option.some.inj (by rw [← hg, ← hji]; exact hx.1)
      subst hgl
      rw [hc]
      dsimp only
      obtain ⟨hcw, hct⟩ := hinit c hc
      refine Sound.ST.bind (R := fun v' s => v' = v ∧ ConstVal c v' ∧
        (initInvAt m gs (n₀ + i) g (i < pre.length)
          (encodeInit g.ty v g.ty.allocSize)).I s) ?_ fun v' => ?_
      · have h := constOk_aux (w := w) c (initInvAt m gs (n₀ + i) g (i < pre.length)
          (encodeInit g.ty v g.ty.allocSize)) hcw (hct ▸ hsized) (Const.gepSigned_of_wf c hcw)
        refine Sound.ST.of_run fun o s hs => ?_
        have hA : InitAddrs m n₀ s := ⟨fun j hj => by rw [hs.1.2.2.1]; exact hgs j hj,
          fun _ _ hj => globalBlock_at hs.1.1.2 hgs hj⟩
        have h' := h.run (o := o) hs
        rw [hv o s hA] at h' ⊢
        exact ⟨rfl, h'⟩
      refine Sound.ST.pure_pre fun hvv => ?_
      subst hvv
      refine (Sound.ST.memWrite (P := fun s => ConstVal c v' ∧
          (initInvAt m gs (n₀ + i) g (i < pre.length)
            (encodeInit g.ty v' g.ty.allocSize)).I s)
        (Q := fun _ s => (initInvAt m gs (n₀ + i) g (i < (pre ++ [(g, p)]).length)
          (encodeInit g.ty v' g.ty.allocSize)).I s) fun s ⟨hcv, h⟩ => ?_).bind
        fun _ => Sound.ST.pure _ fun _ h => ⟨_, rfl, h⟩
      obtain ⟨⟨hinv, hB, hga, hge⟩, -⟩ := h
      obtain ⟨k, hk, hsz⟩ := hinv.2.mem_zip hmem
      have hadm : g.ty.admits v' = true := admits_of_hasTy _ _ (hct ▸ hcv.1)
      cases hig : s.mem.initGlobal p.blk g.ty v' with
      | error e =>
        unfold Mem.initGlobal at hig
        split at hig
        · cases hig; trivial
        · simp [hk, hadm, Nat.le_trans (Ty.storeSize_le_allocSize g.ty) hsz] at hig
      | ok mm =>
        have ⟨hks, hfr⟩ := KeepsSizes.initGlobal hig
        have hpb : p.blk = n₀ + i := by rw [hp, ← hji]
        rw [hpb] at hig
        have ⟨hbl, hH⟩ := initGlobal_self hB hig
        exact ⟨⟨hinv.keep hks hfr, hB.of_blocks hbl, hga, hge⟩, fun _ => hH⟩
    · -- another global
      have hne : p.blk ≠ n₀ + i := by rw [hp]; exact fun h => hji (Nat.add_left_cancel h)
      split
      · rename_i c' hc'
        obtain ⟨hcw, hct⟩ := hinit c' hc'
        refine (constOk_aux c' (initInvAt m gs (n₀ + i) g (i < pre.length)
          (encodeInit g.ty v g.ty.allocSize)) hcw (hct ▸ hsized)
          (Const.gepSigned_of_wf c' hcw)).bind fun v' => ?_
        refine (Sound.ST.memWrite (P := fun s => ConstVal c' v' ∧
            (initInvAt m gs (n₀ + i) g (i < pre.length)
              (encodeInit g.ty v g.ty.allocSize)).I s)
          (Q := fun _ s => (initInvAt m gs (n₀ + i) g
            (i < (pre ++ [(gl, p)]).length) (encodeInit g.ty v g.ty.allocSize)).I s)
          fun s ⟨hcv, h⟩ => ?_).bind fun _ => Sound.ST.pure _ fun _ h => ⟨_, rfl, h⟩
        obtain ⟨⟨hinv, hB, hga, hge⟩, hH⟩ := h
        obtain ⟨k, hk, hsz⟩ := hinv.2.mem_zip hmem
        have hadm : gl.ty.admits v' = true := admits_of_hasTy _ _ (hct ▸ hcv.1)
        cases hig : s.mem.initGlobal p.blk gl.ty v' with
        | error e =>
          unfold Mem.initGlobal at hig
          split at hig
          · cases hig; trivial
          · simp [hk, hadm, Nat.le_trans (Ty.storeSize_le_allocSize gl.ty) hsz] at hig
        | ok mm =>
          have ⟨hks, hfr⟩ := KeepsSizes.initGlobal hig
          have ⟨hbl, hcn⟩ := initGlobal_other hig hne
          refine ⟨⟨hinv.keep hks hfr, hB.of_blocks hbl, hga, hge⟩, fun hlt o ho => ?_⟩
          rw [show (s.setMem mm).mem = mm from rfl, hcn o]
          exact hH (by simp at hlt; omega) o ho
      · -- a declaration: the environment's bytes, which fit its block (`Mem.initGlobal_ofEnv`)
        refine (Sound.ST.chooseEnvs (P := fun s => (initInvAt m gs (n₀ + i) g (i < pre.length)
            (encodeInit g.ty v g.ty.allocSize)).I s)
          (fun _ h => ⟨⟨⟨h.1.1.1.bump .env, h.1.1.2⟩, h.1.2.1, h.1.2.2.1, h.1.2.2.2⟩, h.2⟩)
          gl.ty.allocSize).bind fun ks => ?_
        refine (Sound.ST.memWrite (P := fun s => ks.length = gl.ty.allocSize ∧
            (initInvAt m gs (n₀ + i) g (i < pre.length)
              (encodeInit g.ty v g.ty.allocSize)).I s)
          (Q := fun _ s => (initInvAt m gs (n₀ + i) g
            (i < (pre ++ [(gl, p)]).length) (encodeInit g.ty v g.ty.allocSize)).I s)
          fun s ⟨_, h⟩ => ?_).bind fun _ => Sound.ST.pure _ fun _ h => ⟨_, rfl, h⟩
        obtain ⟨⟨hinv, hB, hga, hge⟩, hH⟩ := h
        obtain ⟨k, hk, hsz⟩ := hinv.2.mem_zip hmem
        have hok := Mem.initGlobal_ofEnv ks hk hsz
        cases hig : s.mem.initGlobal p.blk (.arr gl.ty.allocSize (.int 8))
            (Val.ofEnv gl.ty.allocSize ks) with
        | error e => rw [hok] at hig; cases hig
        | ok mm =>
          have ⟨hks, hfr⟩ := KeepsSizes.initGlobal hig
          have ⟨hbl, hcn⟩ := initGlobal_other hig hne
          refine ⟨⟨hinv.keep hks hfr, hB.of_blocks hbl, hga, hge⟩, fun hlt o ho => ?_⟩
          rw [show (s.setMem mm).mem = mm from rfl, hcn o]
          exact hH (by simp at hlt; omega) o ho
  -- the end: global `i`'s block holds its bytes, owned
  obtain ⟨⟨-, hB, hga, hge⟩, hH⟩ := h
  have hH := hH (by simp [hgsz, hi])
  refine ⟨by rw [hga]; exact hgs i hi, by rw [hge, hga], hB, ?_⟩
  obtain ⟨k, hk, hks, -, -, hkl, -⟩ := hB
  have hlen : (encodeInit g.ty v g.ty.allocSize).length = g.ty.allocSize :=
    length_encodeInit v (Ty.storeSize_le_allocSize g.ty)
  exact own_ownArr (q := ⟨n₀ + i, 0, []⟩) hk hkl (by simp [hlen, hks])
    fun j hj => by simpa using hH j hj

/-- **A global's initialiser, after `initModule`**, for an initialiser that evaluates to `v`
without reading or changing the state (`hv`: an integer, `zeroinitializer`, `null`, `poison` or
`undef`, or an array of those): `st_initModule_global_of`. -/
theorem st_initModule_global {m : Module} (hm : m.wf = .ok ()) {i : Nat} {g : Global}
    (hg : m.globals[i]? = some g) {c : Const} (hc : g.init = some c) {v : Val}
    (hv : (c.eval : M Val) = pure v) (n₀ : Nat) :
    ST (fun s => InitBase s ∧ s.mem.blocks.size = n₀) (initModule m) (fun _ s =>
      s.addrs.globals[i]? = some ⟨n₀ + i, 0, []⟩ ∧
      s.addrs.errno = Start.errnoAddr m s.addrs.globals ∧
      BlkAt s.mem (n₀ + i) g ∧
      own (ownArr ⟨n₀ + i, 0, []⟩ Perm.full (encodeInit g.ty v g.ty.allocSize)) s.mem) :=
  st_initModule_global_of hm hg hc n₀ fun o s _ => by rw [hv]; rfl

/-- The `errno` object's initialiser, `zeroinitializer` of `i32`, is the bytes of `errno ↦ 0`. -/
theorem errnoGlobal_bytes :
    encodeInit Start.errnoGlobal.ty (Val.zeroOf (.int 32)) Start.errnoGlobal.ty.allocSize =
      intBytes 32 [0] := by
  rw [show Start.errnoGlobal.ty = .int 32 from rfl, show (Ty.int 32).allocSize = 4 from rfl,
    show Val.zeroOf (.int 32) = .int 32 (.val 0) from rfl, encodeInit_int32]
  simp [intBytes]

/-- **The initial `errno ↦ 0`** (C17 7.5p3): in a well-formed module whose global `i` is the
link's `errno` object (`Start.errnoGlobal`), local to the module and the first global of its name
(what `Start.errnoAddr` looks up), from a state as in `st_initModule_global` whose memory has `n₀`
blocks, outside a GPU launch, after `initModule` the current thread's `errno` object is block
`n₀ + i` (`ErrnoAt`), holding 0, owned in full: the contracts' `errno ↦ 0` at the start of a run.
The block is the global's (`BlkAt`), which gives the guard of a store to it
(`errnoGlobal_accessOK`). -/
theorem st_initModule_errno {m : Module} (hm : m.wf = .ok ()) {i : Nat}
    (hg : m.globals[i]? = some Start.errnoGlobal)
    (hidx : m.globals.findIdx? (·.name == Start.errnoName) = some i)
    (hloc : m.localGlobals.contains i = true) (hw : w.place = none) (n₀ : Nat) :
    ST (fun s => InitBase s ∧ s.mem.blocks.size = n₀) (initModule m)
      (fun _ s => ErrnoAt s (n₀ + i) ∧ own (ownErrno (n₀ + i) 0) s.mem ∧
        BlkAt s.mem (n₀ + i) Start.errnoGlobal) := by
  refine (st_initModule_global hm hg rfl (v := Val.zeroOf (.int 32)) (Const.eval_zero _) n₀).post
    fun _ s ⟨hgl, he, hB, ho⟩ => ⟨⟨?_, ?_⟩, ?_, hB⟩
  · unfold Libc.errnoHere?
    simp only [hw, Option.isNone_none, ↓reduceIte, he, Start.errnoAddr, hidx, Option.bind_eq_bind,
      Option.bind_some, hloc, hgl]
    rfl
  · obtain ⟨k, hk, hks, -⟩ := hB
    refine ⟨normLive k, ?_, (hks : k.size = 4)⟩
    simp only [globOf, Array.getElem?_map]
    rw [show s.mem.blocks[n₀ + i]? = some k from hk]
    rfl
  · rw [errnoGlobal_bytes] at ho
    exact ho

/-- **The guard of a store to the link's `errno` object** (`BlkAt.accessOK`): a mutable `i32`
global of 4 bytes, aligned to 4, at a block other than null. -/
theorem errnoGlobal_accessOK {mm : Mem} {b : BlockId} (h : BlkAt mm b Start.errnoGlobal)
    (h0 : b ≠ 0) {acc : Mem.Access} : AccessOK (globOf mm) (errnoPtr b) 4 4 acc :=
  h.accessOK rfl h0 (fun _ => rfl) (Nat.le_refl 4) (by decide) (by decide) (Nat.zero_mod 4)

/-- A linked module is well formed (`Start.link_wf`), as `st_initModule_global` asks. -/
theorem link_wf_ok {m lm : Module} {sc : Bool} (h : Start.link m sc = .ok lm) : lm.wf = .ok () := by
  obtain ⟨u, hu⟩ := Start.link_wf h
  exact hu

end

end LLVM2Lean.IR.Own
